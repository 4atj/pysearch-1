mod expr;
#[cfg(feature = "gpu")]
mod gpu;
mod matcher;
mod operator;
mod progress;
mod search;
mod vec;

#[path = "params.rs"]
mod params;

use expr::Expr;
#[cfg(feature = "gpu")]
use gpu::{check_gpu_supported, GpuSearchContext};
use operator::MIN_BINARY_OP_LEN;
use params::*;
use progress::ProgressReporter;
#[cfg(feature = "gpu")]
use search::{add_to_cache, find_variables_and_literals};
use search::{
    find_expressions, find_expressions_inverse, find_expressions_multithread, Cache, CacheLevel,
    HashSetCache,
};

use hashbrown::HashSet;
use std::time::Instant;

fn validate_input() {
    assert!(!INPUTS.is_empty(), "INPUTS must not be empty");
    assert!(!GOAL.is_empty(), "GOAL must not be empty");
    assert!(
        MAX_CACHE_LENGTH >= 1 && MAX_CACHE_LENGTH < MAX_LENGTH,
        "MAX_CACHE_LENGTH must satisfy 1 <= MAX_CACHE_LENGTH < MAX_LENGTH"
    );
    assert!(
        MIN_MULTITHREAD_LENGTH >= 1,
        "MIN_MULTITHREAD_LENGTH must be at least 1"
    );
    assert!(
        GLOBAL_HASH_DEDUPE_MAX_LVL <= MAX_LENGTH,
        "GLOBAL_HASH_DEDUPE_MAX_LVL ({GLOBAL_HASH_DEDUPE_MAX_LVL}) must be at most MAX_LENGTH ({MAX_LENGTH})"
    );
    assert!(
        BUCKETED_HASH_DEDUPE_MAX_LVL <= MAX_LENGTH,
        "BUCKETED_HASH_DEDUPE_MAX_LVL ({BUCKETED_HASH_DEDUPE_MAX_LVL}) must be at most MAX_LENGTH ({MAX_LENGTH})"
    );
    assert!(
        MatcherConfig::MAX_CONFLICT_LENGTH <= MAX_LENGTH,
        "MatcherConfig::MAX_CONFLICT_LENGTH ({}) must be at most MAX_LENGTH ({MAX_LENGTH})",
        MatcherConfig::MAX_CONFLICT_LENGTH
    );

    #[cfg(feature = "gpu")]
    {
        assert!(
            FRONTIER_DEDUPE_MAX_LVL <= MAX_LENGTH,
            "FRONTIER_DEDUPE_MAX_LVL ({FRONTIER_DEDUPE_MAX_LVL}) must be at most MAX_LENGTH ({MAX_LENGTH})"
        );
        assert!(
            MIN_FUSED_LVL <= MAX_LENGTH,
            "MIN_FUSED_LVL ({MIN_FUSED_LVL}) must be at most MAX_LENGTH ({MAX_LENGTH})"
        );
        if MIN_FUSED_LVL <= MAX_LENGTH.saturating_sub(2) {
            assert!(
                MAX_LENGTH >= 4,
                "Fused tail requires MAX_LENGTH >= 4 (got {MAX_LENGTH}); raise MIN_FUSED_LVL above MAX_LENGTH - 2 to disable it"
            );
            assert!(
                MIN_FUSED_LVL >= MAX_LENGTH - 3,
                "MIN_FUSED_LVL ({MIN_FUSED_LVL}) must be at least MAX_LENGTH - 3 ({}) when the fused tail is enabled",
                MAX_LENGTH - 3
            );
            assert!(
                MIN_FUSED_LVL > FRONTIER_DEDUPE_MAX_LVL,
                "MIN_FUSED_LVL ({MIN_FUSED_LVL}) must be greater than FRONTIER_DEDUPE_MAX_LVL ({FRONTIER_DEDUPE_MAX_LVL}) when the fused tail is enabled"
            );
            assert!(
                MAX_CACHE_LENGTH >= 2,
                "Fused tail requires MAX_CACHE_LENGTH >= 2 (got {MAX_CACHE_LENGTH})"
            );
        }
    }

    if MatcherConfig::EXACT_GOAL && !MatcherConfig::MATCH_1BY1 {
        eprintln!(
            "Warning: MatcherConfig::EXACT_GOAL is true while MatcherConfig::MATCH_1BY1 is false. \
             Exact-goal matching checks element-by-element equality and rejects early; \
             consider setting `MatcherConfig::MATCH_1BY1` to `true`."
        );
    }
    if MatcherConfig::EXACT_GOAL && MatcherConfig::MAX_BUCKET_SIZE.is_none() {
        eprintln!(
            "Warning: MatcherConfig::EXACT_GOAL is true while MatcherConfig::MAX_BUCKET_SIZE is None. \
             This disables both `output[0]` bucketing/pruning for goal matching (CPU bucket DFS, \
             sorted range/tile skipping) and O(1) `out0` hash lookup on CPU and GPU; \
             consider setting `MatcherConfig::MAX_BUCKET_SIZE` to `Some(1024)`."
        );
    }

    if let Some(size) = MatcherConfig::MAX_BUCKET_SIZE {
        assert!(
            size >= 32,
            "Bucket size is too small; it should be at least 32"
        );
    }

    for i in INPUTS {
        assert_eq!(
            i.vec.len(),
            GOAL.len(),
            "INPUTS and GOAL must have equal length"
        );
        assert_ne!(i.max_uses, 0, "INPUTS maximum uses must be non-zero");
        assert!(
            i.min_uses <= i.max_uses,
            "INPUTS minimum uses must not exceed maximum uses"
        );
        assert!(
            !i.name.is_empty() && i.name.len() <= MAX_LENGTH,
            "INPUTS name length must be in 1..=MAX_LENGTH"
        );
    }

    let min_uses_sum = INPUTS.iter().map(|i| i.min_uses as usize).sum::<usize>();
    assert!(
        if BINARY_OPERATORS.is_empty() {
            min_uses_sum <= 1
        } else {
            min_uses_sum.saturating_mul(1 + MIN_BINARY_OP_LEN) <= MAX_LENGTH + 1
        },
        "The minimum uses requirement will never be met"
    );

    let mut input_set = HashSet::new();
    for i in 0..INPUTS[0].vec.len() {
        let mut input = [0; INPUTS.len()];
        for j in 0..INPUTS.len() {
            input[j] = INPUTS[j].vec[i];
        }
        assert!(input_set.insert(input), "duplicated input {:?}", input);
    }
}

fn run_cpu_level(cache: &mut Cache, hashset_cache: &mut HashSetCache, n: usize) {
    if n >= MIN_MULTITHREAD_LENGTH {
        find_expressions_multithread(cache, hashset_cache, n);
    } else {
        find_expressions(cache, hashset_cache, n);
    }
}

fn main() {
    validate_input();

    #[cfg(feature = "gpu")]
    {
        println!("GPU compilation: ENABLED");
        #[cfg(feature = "cuda")]
        println!("Backend: CUDA");
        #[cfg(feature = "vulkan")]
        println!("Backend: Vulkan");
        #[cfg(feature = "metal")]
        println!("Backend: Metal");
        #[cfg(feature = "hip")]
        println!("Backend: HIP");
        #[cfg(not(any(
            feature = "cuda",
            feature = "vulkan",
            feature = "hip",
            feature = "metal"
        )))]
        compile_error!(
            "The 'gpu' feature was enabled without a backend. Please choose one: \
                --features cuda, --features vulkan, --features hip, or --features metal"
        );
        if let Err(err) = check_gpu_supported() {
            eprintln!("GPU support check failed: {err}");
            std::process::exit(1);
        }
    }
    #[cfg(not(feature = "gpu"))]
    {
        println!("GPU compilation: DISABLED (Running pure CPU)");
    }

    let mut cache: Cache = vec![CacheLevel {
        exprs: Vec::new(),
        out0_buckets: Vec::new(),
    }];
    let mut hashset_cache: HashSetCache = HashSetCache::new();
    let mut total_count = 0;

    println!("sizeof(Expr) = {}", std::mem::size_of::<Expr>());
    let start = Instant::now();

    #[cfg(feature = "gpu")]
    let mut gpu_ctx: Option<GpuSearchContext> = None;

    for n in 1..=MAX_LENGTH {
        let stage_label = match n {
            0..=MAX_CACHE_LENGTH | MAX_LENGTH => format!("Finding length {n}"),
            _ => format!("Finding length {n}-{MAX_LENGTH}"),
        };
        println!("{stage_label}...");

        let layer_start = Instant::now();
        let cpu_stage = n <= MAX_CACHE_LENGTH || !cfg!(feature = "gpu");
        let mut stage_reporter = cpu_stage.then(|| ProgressReporter::start(&stage_label));

        if n <= MAX_CACHE_LENGTH {
            run_cpu_level(&mut cache, &mut hashset_cache, n);
        } else {
            #[cfg(feature = "gpu")]
            {
                let ctx = gpu_ctx.as_mut().unwrap_or_else(|| {
                    eprintln!("GPU context was not initialized");
                    std::process::exit(1);
                });
                if let Err(err) = ctx.search_root_len(&cache, n, &stage_label) {
                    eprintln!("GPU search failed at length {n}: {err}");
                    std::process::exit(1);
                }
                let mut cn = Vec::new();
                find_variables_and_literals(&mut cn, n);
                add_to_cache(cn, &mut cache, &mut hashset_cache);
                if !cache[n].exprs.is_empty() {
                    if let Err(err) = ctx.upload_cache_level(&cache, n) {
                        eprintln!("Failed to upload cache level {n} to GPU: {err}");
                        std::process::exit(1);
                    }
                    if let Err(err) = ctx.upload_global_hash(&cache, &hashset_cache) {
                        eprintln!("Failed to upload global hash at length {n} to GPU: {err}");
                        std::process::exit(1);
                    }
                }
            }
            #[cfg(not(feature = "gpu"))]
            run_cpu_level(&mut cache, &mut hashset_cache, n);
        }
        if let Some(reporter) = stage_reporter.as_mut() {
            reporter.finish();
        }

        let count = cache[n].exprs.len();
        total_count += count;
        let time = layer_start.elapsed();
        println!("{}", progress::format_summary("Cached", count, time));

        let total_time = start.elapsed();
        println!(
            "{}\n",
            progress::format_summary("Total", total_count, total_time)
        );

        if ENABLE_INVERSE_SEARCH && n == MAX_CACHE_LENGTH {
            let inverse_label =
                format!("Finding length {n}-{} with invertible operators", 2 * n + 1);
            println!("{inverse_label}...");
            let inverse_start = Instant::now();
            let mut inverse_reporter = ProgressReporter::start(&inverse_label);
            find_expressions_inverse(&cache, &hashset_cache);
            inverse_reporter.finish();
            let time = inverse_start.elapsed();
            println!(
                "Explored expressions with invertible operators in {}\n",
                progress::format_summary_duration(time)
            );
        }

        #[cfg(feature = "gpu")]
        if n == MAX_CACHE_LENGTH {
            match GpuSearchContext::new(&cache, &hashset_cache) {
                Ok(ctx) => gpu_ctx = Some(ctx),
                Err(err) => {
                    eprintln!("Failed to initialize GPU: {err}");
                    std::process::exit(1);
                }
            }
        }
    }
    println!();
}
