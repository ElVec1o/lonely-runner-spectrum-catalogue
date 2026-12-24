mod common;
use common::*;
use lonely::{algo_a, algo_b, table};

#[test]
fn controls_a_and_b() {
    for (v, e) in controls() {
        let a = algo_a::ml(&v).unwrap();
        let b = algo_b::ml(&v).unwrap();
        assert_eq!(a.value, e, "A on {:?}", v);
        assert_eq!(b, e, "B on {:?}", v);
        assert!(table::check_set(&v, e).is_ok());
    }
}

#[test]
fn interval_sets_have_ml_one_over_n_plus_one() {
    for n in 1..=40u64 {
        let v: Vec<u64> = (1..=n).collect();
        assert_eq!(algo_a::ml(&v).unwrap().value, (1, n + 1), "A [{}]", n);
        assert_eq!(algo_b::ml(&v).unwrap(), (1, n + 1), "B [{}]", n);
    }
}

#[test]
fn kravitz_family_two_over_two_n_plus_one() {
    // [n-1] u {2n}: ML = 2/(2n+1) (Kravitz, Theorem 5.1 with s = 2), n = 3..40
    for n in 3..=40u64 {
        let v = lonely::gens::kravitz_set(n, 2);
        assert_eq!(algo_a::ml(&v).unwrap().value, (2, 2 * n + 1), "A n={}", n);
        assert_eq!(algo_b::ml(&v).unwrap(), (2, 2 * n + 1), "B n={}", n);
    }
    // s/(ns+1) for s = 1..8
    for n in 3..=14u64 {
        for s in 1..=8u64 {
            let v = lonely::gens::kravitz_set(n, s);
            let e = lonely::reduce((s, n * s + 1));
            assert_eq!(algo_a::ml(&v).unwrap().value, e);
            assert_eq!(algo_b::ml(&v).unwrap(), e);
        }
    }
}

#[test]
fn three_over_three_n_plus_two_at_n_7_and_13() {
    // {1..n-2, n, 3(n-1)} has ML = 3/(3n+2) for n = 7, 13 (Theorem V with r = n-1, m = 3)
    for (n, e) in [(7u64, (3u64, 23u64)), (13, (3, 41))] {
        let mut v: Vec<u64> = (1..=n - 2).collect();
        v.push(n);
        v.push(3 * (n - 1));
        assert_eq!(algo_a::ml(&v).unwrap().value, e);
        assert_eq!(algo_b::ml(&v).unwrap(), e);
        assert_eq!(lonely::gens::theorem_v_set(n, n - 1, 3), v);
    }
}

#[test]
fn pairs_formula() {
    // {a,b} coprime, a+b odd: ML = (a+b-1)/(2(a+b)); both odd: 1/2
    for a in 1..=40u64 {
        for b in (a + 1)..=40u64 {
            let v = vec![a, b];
            let g = gcd(a, b);
            let (a1, b1) = (a / g, b / g);
            let e = if a1 % 2 == 1 && b1 % 2 == 1 { (1, 2) } else { lonely::reduce((a1 + b1 - 1, 2 * (a1 + b1))) };
            assert_eq!(algo_a::ml(&v).unwrap().value, e, "A {:?}", v);
            assert_eq!(algo_b::ml(&v).unwrap(), e, "B {:?}", v);
        }
    }
}

#[test]
fn dilation_invariance() {
    // ML(c V) = ML(V)
    let mut rng = SplitMix64(7);
    for _ in 0..50 {
        let v = rng.set(4, 20);
        let c = 2 + rng.below(5);
        let w: Vec<u64> = v.iter().map(|x| x * c).collect();
        assert_eq!(algo_a::ml(&v).unwrap().value, algo_a::ml(&w).unwrap().value);
        assert_eq!(algo_b::ml(&v).unwrap(), algo_b::ml(&w).unwrap());
    }
}
