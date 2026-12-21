//! Per-stage progress fraction with an in-place stderr reporter.

use std::cell::Cell;
use std::fmt;
use std::io::{self, IsTerminal, Write};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Mutex, OnceLock};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

const FRACTION_SCALE: f64 = 1_000_000.0;
const REPORT_INTERVAL: Duration = Duration::from_millis(100);

static FRACTION: AtomicU64 = AtomicU64::new(0);
static WORK_DONE: AtomicU64 = AtomicU64::new(0);
static WORK_TOTAL: AtomicU64 = AtomicU64::new(1);
static PHASE_START: AtomicU64 = AtomicU64::new(0);
static PHASE_SPAN: AtomicU64 = AtomicU64::new(FRACTION_SCALE as u64);
thread_local! {
    static RECURSION_DEPTH: Cell<u32> = const { Cell::new(0) };
}

pub struct RecursionGuard(bool);

impl Drop for RecursionGuard {
    fn drop(&mut self) {
        if self.0 {
            RECURSION_DEPTH.with(|d| d.set(d.get() - 1));
        }
    }
}

pub fn recursion_guard() -> RecursionGuard {
    RECURSION_DEPTH.with(|d| d.set(d.get() + 1));
    RecursionGuard(true)
}
static OUTPUT_LOCK: Mutex<()> = Mutex::new(());
static LINE_VISIBLE: AtomicBool = AtomicBool::new(false);
static LABEL: Mutex<String> = Mutex::new(String::new());
static START_TIME: Mutex<Option<Instant>> = Mutex::new(None);

/// Cloneable handle to the active stage's progress fraction.
#[derive(Clone, Copy)]
pub struct Progress;

impl Progress {
    // Keep progress monotonic within a phase so coarse and finer updates can
    // be interleaved without the displayed percentage moving backwards.
    pub fn set(&self, fraction: f64) {
        let scaled = (fraction.clamp(0.0, 1.0) * FRACTION_SCALE) as u64;
        FRACTION.fetch_max(scaled, Ordering::Relaxed);
    }

    fn get(&self) -> f64 {
        FRACTION.load(Ordering::Relaxed) as f64 / FRACTION_SCALE
    }
}

fn begin_phase(start: f64, span: f64, total: u64) {
    PHASE_START.store((start * FRACTION_SCALE) as u64, Ordering::Relaxed);
    PHASE_SPAN.store((span * FRACTION_SCALE) as u64, Ordering::Relaxed);
    WORK_TOTAL.store(total.max(1), Ordering::Relaxed);
    WORK_DONE.store(0, Ordering::Relaxed);
}

fn set_label(label: &str) {
    *LABEL.lock().unwrap_or_else(|e| e.into_inner()) = label.to_string();
}

fn current_label() -> String {
    LABEL.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

fn reset_start() {
    *START_TIME.lock().unwrap_or_else(|e| e.into_inner()) = Some(Instant::now());
}

fn current_elapsed(fallback: Instant) -> Duration {
    START_TIME
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .map_or(fallback.elapsed(), |start| start.elapsed())
}

/// Use a determinate work phase covering the full stage (used by inverse
/// search and other loops with a known unit total).
pub fn begin_work(total: u64) {
    begin_phase(0.0, 1.0, total);
}

/// Start a labeled subphase occupying `span` of the stage. Subsequent calls
/// reset the displayed fraction and timer for the new operation.
pub fn begin_substage(label: &str, span: f64, total: u64) {
    Progress.set(0.0);
    FRACTION.store(0, Ordering::Relaxed);
    reset_start();
    set_label(label);
    begin_phase(0.0, span, total);
}

/// Continue from the percentage already reached, spreading the remaining
/// fraction over a new total.
pub fn begin_tail_work(total: u64) {
    let start = Progress.get();
    begin_phase(start, (1.0 - start).max(0.0), total);
}

pub fn advance_work(units: u64) {
    if units == 0 || RECURSION_DEPTH.with(|d| d.get()) > 0 {
        return;
    }
    let done = WORK_DONE
        .fetch_add(units, Ordering::Relaxed)
        .saturating_add(units);
    let total = WORK_TOTAL.load(Ordering::Relaxed);
    if total > 0 {
        let ratio = (done as f64 / total as f64).min(1.0);
        let start = PHASE_START.load(Ordering::Relaxed) as f64;
        let span = PHASE_SPAN.load(Ordering::Relaxed) as f64;
        let scaled = start + span * ratio;
        FRACTION.fetch_max(scaled as u64, Ordering::Relaxed);
    }
}

pub fn complete_work() {
    Progress.set(1.0);
}

fn stderr_is_interactive() -> bool {
    static INTERACTIVE: OnceLock<bool> = OnceLock::new();
    *INTERACTIVE.get_or_init(|| io::stderr().is_terminal())
}

fn output_lock() -> std::sync::MutexGuard<'static, ()> {
    OUTPUT_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

pub fn println_match(args: fmt::Arguments<'_>) {
    let _guard = output_lock();
    if LINE_VISIBLE.swap(false, Ordering::Relaxed) {
        let mut stderr = io::stderr().lock();
        let _ = write!(stderr, "\r\x1b[2K");
        let _ = stderr.flush();
    }
    let mut stdout = io::stdout().lock();
    let _ = stdout.write_fmt(args);
    let _ = stdout.write_all(b"\n");
    let _ = stdout.flush();
}

pub struct ProgressReporter {
    stop: Option<mpsc::Sender<()>>,
    thread: Option<JoinHandle<()>>,
}

/// Format whole seconds with up to three units. Seconds are dropped once the
/// duration reaches a day so the output stays to three fields.
fn format_whole_duration(total: u64) -> String {
    let days = total / 86_400;
    let hours = (total % 86_400) / 3_600;
    let minutes = (total % 3_600) / 60;
    let seconds = total % 60;
    if days > 0 {
        format!("{days}d {hours:02}h {minutes:02}m")
    } else if hours > 0 {
        format!("{hours}h {minutes:02}m {seconds:02}s")
    } else if minutes > 0 {
        format!("{minutes}m {seconds:02}s")
    } else {
        format!("{seconds}s")
    }
}

/// Insert thousands separators so large expression counts stay readable.
pub(crate) fn format_count(count: usize) -> String {
    let digits = count.to_string();
    let len = digits.len();
    let mut out = String::with_capacity(len + len / 3);
    for (i, ch) in digits.chars().enumerate() {
        if i > 0 && (len - i) % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out
}

pub(crate) fn format_duration(duration: Duration) -> String {
    let secs = duration.as_secs_f64();
    if secs < 60.0 {
        format!("{secs:.1}s")
    } else {
        format_whole_duration(duration.as_secs())
    }
}

/// Detailed duration for summary lines: two decimals with an adaptive
/// sub-second unit, falling back to the compact multi-unit format at a minute.
pub(crate) fn format_summary_duration(duration: Duration) -> String {
    let nanos = duration.as_nanos();
    if nanos < 1_000 {
        return format!("{nanos}ns");
    }
    if nanos < 1_000_000 {
        let micros = nanos as f64 / 1_000.0;
        if micros < 999.995 {
            return format!("{micros:.2}µs");
        }
    }
    if nanos < 1_000_000_000 {
        let millis = nanos as f64 / 1_000_000.0;
        if millis < 999.995 {
            return format!("{millis:.2}ms");
        }
    }
    let secs = duration.as_secs_f64();
    if secs < 60.0 {
        format!("{secs:.2}s")
    } else {
        format_whole_duration(duration.as_secs())
    }
}

/// Format a count/duration summary, aligning the common labels.
pub(crate) fn format_summary(label: &str, count: usize, duration: Duration) -> String {
    let label = format!("{label}:");
    format!(
        "{label:<7} {} expressions in {}",
        format_count(count),
        format_summary_duration(duration)
    )
}

fn format_eta(duration: Duration) -> String {
    let secs = duration.as_secs_f64();
    if secs < 60.0 {
        format!("{}s", secs.ceil().max(1.0) as u64)
    } else {
        format_whole_duration(duration.as_secs())
    }
}

fn format_progress(label: &str, fraction: f64, elapsed: Duration) -> String {
    let eta = if fraction <= 0.0 || elapsed < Duration::from_secs(1) {
        "?".to_string()
    } else {
        let remaining = elapsed.as_secs_f64() * (1.0 / fraction - 1.0);
        format_eta(Duration::from_secs_f64(remaining.max(0.0)))
    };
    format!(
        "Progress ({label}): {:.1}% | elapsed {} | ETA {}",
        fraction * 100.0,
        format_duration(elapsed),
        eta
    )
}

impl ProgressReporter {
    pub fn start(label: &str) -> Self {
        FRACTION.store(0, Ordering::Relaxed);
        LINE_VISIBLE.store(false, Ordering::Relaxed);
        reset_start();
        set_label(label);
        let (stop, receiver) = mpsc::channel();
        let thread = thread::Builder::new()
            .name("progress".into())
            .spawn(move || {
                let started = Instant::now();
                let interactive = stderr_is_interactive();
                loop {
                    match receiver.recv_timeout(REPORT_INTERVAL) {
                        Ok(()) | Err(RecvTimeoutError::Disconnected) => break,
                        Err(RecvTimeoutError::Timeout) => {
                            let progress = Progress;
                            let elapsed = current_elapsed(started);
                            let label = current_label();
                            let line = format_progress(&label, progress.get(), elapsed);
                            let _guard = output_lock();
                            let mut stderr = io::stderr().lock();
                            if interactive {
                                let _ = write!(stderr, "\r\x1b[2K{line}");
                                LINE_VISIBLE.store(true, Ordering::Relaxed);
                            } else {
                                let _ = writeln!(stderr, "{line}");
                            }
                            let _ = stderr.flush();
                        }
                    }
                }
                let _guard = output_lock();
                if interactive && LINE_VISIBLE.swap(false, Ordering::Relaxed) {
                    let mut stderr = io::stderr().lock();
                    let _ = write!(stderr, "\r\x1b[2K");
                    let _ = stderr.flush();
                }
            })
            .expect("failed to spawn progress reporter thread");
        Self {
            stop: Some(stop),
            thread: Some(thread),
        }
    }

    #[cfg(feature = "gpu")]
    pub fn handle(&self) -> Progress {
        Progress
    }

    pub fn finish(&mut self) {
        if let Some(stop) = self.stop.take() {
            let _ = stop.send(());
        }
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

impl Drop for ProgressReporter {
    fn drop(&mut self) {
        self.finish();
    }
}
