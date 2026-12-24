mod common;
use common::*;
use lonely::{algo_a, algo_b, table};

/// 2400 random sets: A and B agree, the witness time realises the value, and `ge` is a sharp threshold.
#[test]
fn random_cross_checks_a_vs_b() {
    let mut rng = SplitMix64(0x2026_1224);
    let mut checked = 0;
    for i in 0..2400u64 {
        let k = 1 + (rng.below(8)) as usize; // 1..8 speeds
        let maxv = [12u64, 25, 60, 120][(i % 4) as usize].max(k as u64);
        let v = rng.set(k, maxv);
        let a = algo_a::ml(&v).unwrap();
        let b = algo_b::ml(&v).unwrap();
        assert_eq!(a.value, b, "A != B on {:?}", v);
        assert_eq!(gcd(a.value.0, a.value.1), 1, "not in lowest terms: {:?}", v);
        assert_eq!(lonely::min_dist_at(&v, a.witness).unwrap(), a.value, "witness {:?}", v);
        // sharp threshold
        assert!(algo_b::ge(&v, a.value.0, a.value.1).unwrap());
        assert!(table::check_set(&v, a.value).is_ok());
        checked += 1;
    }
    assert_eq!(checked, 2400);
}

/// A against an independent brute-force grid: max over t = p/q, q <= 2 max V (rational times of bounded denominator).
#[test]
fn a_against_rational_grid() {
    let mut rng = SplitMix64(99);
    for _ in 0..300 {
        let k = 2 + rng.below(5) as usize;
        let v = rng.set(k, 30);
        let d = 2 * v.iter().max().unwrap();
        let mut best = (0u64, 1u64);
        for q in 1..=d {
            for p in 0..=q {
                let m = lonely::min_dist_at(&v, (p, q)).unwrap();
                if m.0 * best.1 > best.0 * m.1 {
                    best = m;
                }
            }
        }
        assert_eq!(algo_a::ml(&v).unwrap().value, best, "{:?}", v);
    }
}

#[test]
fn ge_is_monotone_and_exact_at_ml() {
    let mut rng = SplitMix64(5);
    for _ in 0..200 {
        let k = 2 + rng.below(5) as usize;
        let v = rng.set(k, 40);
        let (p, q) = algo_a::ml(&v).unwrap().value;
        assert!(algo_b::ge(&v, p, q).unwrap());
        // just above: (p q' + 1)/(q q') with q' = 4 max V, still below the next candidate
        let qq = 4 * v.iter().max().unwrap();
        assert!(!algo_b::ge(&v, p * qq + 1, q * qq).unwrap(), "{:?}", v);
        assert!(algo_b::ge(&v, p * qq - 1, q * qq).unwrap(), "{:?}", v);
    }
}

#[test]
fn input_validation() {
    assert!(algo_a::ml(&[]).is_err());
    assert!(algo_a::ml(&[0, 3]).is_err());
    assert!(algo_b::ml(&[]).is_err());
    assert!(algo_b::ge(&[1, 2], 1, 0).is_err());
    assert!(algo_a::ml(&[lonely::MAX_SPEED + 1]).is_err());
    assert!(algo_b::ml(&[lonely::MAX_SPEED + 1]).is_err());
    // duplicates are a set
    assert_eq!(algo_a::ml(&[3, 3, 4]).unwrap().value, algo_a::ml(&[3, 4]).unwrap().value);
    assert_eq!(algo_b::ml(&[3, 3, 4]).unwrap(), algo_b::ml(&[3, 4]).unwrap());
}
