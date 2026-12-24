//! Regression for the coprime-numerator bug of 2026-10-18 (a retracted value: an exact 1/9 was reported as 2/25
//! by a routine that kept only candidate times k/L with gcd(k, L) = 1) and for routines that return a value that
//! is not in lowest terms.
mod common;
use common::*;
use lonely::{algo_a, algo_a::Fault, algo_b};

const REG: [u64; 12] = [1, 4, 6, 7, 10, 11, 12, 13, 16, 17, 19, 23];

#[test]
fn regression_row_is_one_ninth_in_both_algorithms() {
    assert_eq!(algo_a::ml(&REG).unwrap().value, (1, 9));
    assert_eq!(algo_b::ml(&REG).unwrap(), (1, 9));
}

#[test]
fn coprime_numerator_variant_gives_two_twentyfifths_and_is_caught() {
    let bugged = algo_a::ml_with(&REG, Fault::CoprimeNumeratorOnly).unwrap().value;
    assert_eq!(bugged, (2, 25), "the injected bug must reproduce the retracted value");
    let f = |v: &[u64]| algo_a::ml_with(v, Fault::CoprimeNumeratorOnly).unwrap().value;
    let failures = suite(&f);
    assert!(!failures.is_empty(), "the suite must catch the coprime-numerator bug");
    assert!(failures.iter().any(|m| m.contains("1,4,6,7") || m.contains("[1, 4, 6, 7")), "the regression row must be what catches it: {:?}", failures);
}

#[test]
fn regression_row_is_load_bearing() {
    // the bugged variant passes at least one other control: only the regression row (and its kin) reveals it
    let f = |v: &[u64]| algo_a::ml_with(v, Fault::CoprimeNumeratorOnly).unwrap().value;
    let passed_some = controls().iter().any(|(v, e)| f(v) == *e);
    assert!(passed_some);
}

#[test]
fn unreduced_variant_is_caught_by_the_lowest_terms_check() {
    let f = |v: &[u64]| algo_a::ml_with(v, Fault::NoReduce).unwrap().value;
    let failures = suite(&f);
    assert!(failures.iter().any(|m| m.contains("lowest terms")), "{:?}", failures);
    // and the control values are what exposes it too
    assert!(!failures.is_empty());
}

#[test]
fn correct_routines_pass_the_suite() {
    let fa = |v: &[u64]| algo_a::ml(v).unwrap().value;
    let fb = |v: &[u64]| algo_b::ml(v).unwrap();
    assert!(suite(&fa).is_empty(), "{:?}", suite(&fa));
    assert!(suite(&fb).is_empty(), "{:?}", suite(&fb));
}

#[test]
fn every_value_returned_is_in_lowest_terms_and_numerator_coprime() {
    let mut rng = SplitMix64(1018);
    for _ in 0..500 {
        let k = 1 + rng.below(8) as usize;
        let v = rng.set(k, 60);
        let a = algo_a::ml(&v).unwrap().value;
        let b = algo_b::ml(&v).unwrap();
        assert_eq!(gcd(a.0, a.1), 1);
        assert_eq!(gcd(b.0, b.1), 1);
    }
}
