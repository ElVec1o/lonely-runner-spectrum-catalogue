mod common;
use lonely::{algo_a, algo_b, gens};

/// Theorem V grid: ML([N]\{r} u {m r}) = max(1/(N+1), m/(m r + beta)) for 2 <= N <= 26, N/2 < r <= N, 2 <= m <= 8.
#[test]
fn theorem_v_grid() {
    let mut rows = 0;
    for n in 2..=26u64 {
        for r in (n / 2 + 1)..=n {
            for m in 2..=8u64 {
                let v = gens::theorem_v_set(n, r, m);
                let e = gens::theorem_v_value(n, r, m);
                assert_eq!(algo_a::ml(&v).unwrap().value, e, "A N={} r={} m={}", n, r, m);
                assert_eq!(algo_b::ml(&v).unwrap(), e, "B N={} r={} m={}", n, r, m);
                assert_eq!(e == (1, n + 1), gens::theorem_v_tight(n, r, m), "tightness criterion N={} r={} m={}", n, r, m);
                rows += 1;
            }
        }
    }
    assert!(rows > 700);
}

#[test]
fn tight_examples_of_the_paper() {
    // {1..11,13,24}: N = 13, r = 12, m = 2 is tight; {1..11,13,36}: m = 3 is not (3/41)
    assert!(gens::theorem_v_tight(13, 12, 2));
    assert!(!gens::theorem_v_tight(13, 12, 3));
    assert_eq!(gens::theorem_v_value(13, 12, 3), (3, 41));
    // N = 31, r = 30: m = 2, 3 tight (1/32), m = 4 gives 4/127
    assert!(gens::theorem_v_tight(31, 30, 2));
    assert!(gens::theorem_v_tight(31, 30, 3));
    assert_eq!(gens::theorem_v_value(31, 30, 4), (4, 127));
    let v = gens::theorem_v_set(31, 30, 4);
    assert_eq!(algo_a::ml(&v).unwrap().value, (4, 127));
    assert_eq!(algo_b::ml(&v).unwrap(), (4, 127));
}

#[test]
fn fan_sun_family_four_speeds() {
    // (8, 4s+3, 4s+11, 4s+19) -> (2s+7)/(8s+30), s = 1..12 ; {3,8,11,19} -> 7/30 is s = 1... check the family directly
    for s in 1..=12u64 {
        let v = vec![8, 4 * s + 3, 4 * s + 11, 4 * s + 19];
        let e = lonely::reduce((2 * s + 7, 8 * s + 30));
        assert_eq!(algo_a::ml(&v).unwrap().value, e, "s={}", s);
        assert_eq!(algo_b::ml(&v).unwrap(), e, "s={}", s);
    }
    assert_eq!(algo_a::ml(&[3, 8, 11, 19]).unwrap().value, (7, 30));
    assert_eq!(algo_a::ml(&[1, 7, 8, 15]).unwrap().value, (5, 22));
}

#[test]
fn k_table_agrees_with_definition_and_mod_six_law_for_small_n() {
    // K(n) = 1 unless n = 1 (mod 6) for 3 <= n <= 211 (the table of the catalogue); K(7) = 2, K(31) = 3, K(211) = 5
    for n in 3..=211u64 {
        let k = gens::k_of(n);
        if n % 6 != 1 {
            assert_eq!(k.k, 1, "n={}", n);
        }
    }
    assert_eq!(gens::k_of(7).k, 2);
    assert_eq!(gens::k_of(31).k, 3);
    assert_eq!(gens::k_of(211).k, 5);
}
