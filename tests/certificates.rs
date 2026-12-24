mod common;
use common::*;
use lonely::cert::{self, Cert};
use lonely::algo_a;

#[test]
fn certificates_for_controls_check() {
    for (v, e) in controls() {
        let c = cert::make(&v).unwrap();
        assert_eq!((c.p, c.q), e);
        assert!(c.check().is_ok(), "{:?}", v);
        // text round trip
        let c2 = Cert::parse(&c.to_text()).unwrap();
        assert_eq!(c, c2);
        assert!(c2.check().is_ok());
    }
}

#[test]
fn certificate_of_v1_matches_the_lean_witness() {
    // LonelyNPWindow.lean: V1_isML uses witness (v, s) = (16, 11) and C = 34 for {1,5,6,11,16,17}, 5/33;
    // V2_isML uses (5, 4) and C = 36 for {1,2,3,4,5,7,18}, 3/23.
    let c1 = cert::make(&[1, 5, 6, 11, 16, 17]).unwrap();
    assert_eq!((c1.p, c1.q, c1.wv, c1.ws, c1.c), (5, 33, 16, 11, 34));
    let c2 = cert::make(&[1, 2, 3, 4, 5, 7, 18]).unwrap();
    assert_eq!((c2.p, c2.q, c2.wv, c2.ws, c2.c), (3, 23, 5, 4, 36));
}

/// Single-integer corruptions: every accepted corrupted certificate must still be TRUE (soundness),
/// and the large majority must be rejected.
#[test]
fn corrupted_certificates_are_rejected_or_still_true() {
    let mut rng = SplitMix64(0xBAD);
    let sets: Vec<Vec<u64>> = vec![vec![1, 5, 6, 11, 16, 17], vec![1, 2, 3, 4, 5, 7, 18], vec![1, 3, 4, 7], vec![3, 4, 7, 11], vec![1, 2, 3, 4, 5]];
    let (mut total, mut rejected) = (0, 0);
    for v in &sets {
        let good = cert::make(v).unwrap();
        for _ in 0..220 {
            let mut c = good.clone();
            match rng.below(5) {
                0 => c.p = (c.p as i64 + [-2i64, -1, 1, 2][rng.below(4) as usize]).max(0) as u64,
                1 => c.q = (c.q as i64 + [-2i64, -1, 1, 2][rng.below(4) as usize]).max(1) as u64,
                2 => c.wv = (c.wv as i64 + [-1i64, 1, 2][rng.below(3) as usize]).max(0) as u64,
                3 => c.ws = (c.ws as i64 + [-1i64, 1, 2][rng.below(3) as usize]).max(0) as u64,
                _ => c.c = (c.c as i64 + [-3i64, -1, 1, 3][rng.below(4) as usize]).max(0) as u64,
            }
            total += 1;
            if c == good {
                continue;
            }
            match c.check() {
                Err(_) => rejected += 1,
                Ok(()) => {
                    // accepted: the claim for the (unchanged) set must be true
                    let a = algo_a::ml(&c.v).unwrap();
                    let (g, _) = (gcd(c.p, c.q), 0);
                    assert_eq!(a.value, (c.p / g, c.q / g), "accepted a FALSE certificate: {:?}", c);
                }
            }
        }
    }
    assert!(total >= 1000);
    assert!(rejected * 10 >= total * 7, "only {} of {} corrupted certificates rejected", rejected, total);
}

#[test]
fn wrong_value_and_wrong_set_are_rejected() {
    let good = cert::make(&[1, 5, 6, 11, 16, 17]).unwrap();
    // claim a larger value with the same witness
    let mut c = good.clone();
    c.p = 6;
    assert!(c.check().is_err());
    // claim a smaller value: witness is fine but the exhaustive check must fail
    let mut c = good.clone();
    c.p = 4;
    c.q = 33;
    assert!(c.check().is_err());
    // a different set with the old data
    let mut c = good.clone();
    c.v = vec![1, 5, 6, 11, 16, 18];
    assert!(c.check().is_err());
    // missing / malformed text
    assert!(Cert::parse("V 1 2").is_err());
    assert!(Cert::parse("lonely-certificate 1\nV 1 2\n").is_err());
    assert!(Cert::parse("lonely-certificate 2\nV 1 2\n").is_err());
}

#[test]
fn emit_lean_has_the_expected_shape() {
    let c = cert::make(&[1, 5, 6, 11, 16, 17]).unwrap();
    let t = cert::emit_lean(&c, "V1_isML");
    assert!(t.contains("isML_of_check"));
    assert!(t.contains("⟨16, by decide, 11, by decide, by decide⟩ 34"));
    assert!(t.contains("not compiled"));
}
