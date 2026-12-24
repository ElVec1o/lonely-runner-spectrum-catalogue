//! Algorithm B: an exact threshold decision and ML, written independently of Algorithm A.
//!
//! Decision `ge(V, a/b)`: ML(V) >= a/b iff there is t in [0,1) with ||t v|| >= a/b for every v in V.
//! For one v, {t in [0,1] : ||t v|| >= a/b} is the union over j = 0..v-1 of the closed intervals
//!     [ (j b + a) / (v b) ,  ((j+1) b - a) / (v b) ]      (nonempty iff 2a <= b).
//! The n unions are intersected by a two-pointer sweep over exact rationals (cross-multiplied
//! u128 comparisons); the answer is "the intersection is nonempty".
//!
//! ML itself: ML(V) = b/(v+w) for some v, w in V (so its reduced denominator is at most D = 2 max V).
//! Bisect on the dyadic thresholds x/Q (Q = 2^40) for the largest passing x; then ML lies in
//! [x/Q, (x+1)/Q), an interval shorter than 1/D^2 (D <= 2^19), so it contains at most one fraction of
//! denominator <= D; the smallest denominator q for which some p/q lies in the interval gives ML = p/q.
//! No candidate-time list of Algorithm A is used.

use crate::MAX_SPEED;

type Q = (u128, u128); // numerator, denominator (denominator > 0), not reduced

fn gcd128(a: u128, b: u128) -> u128 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// x < y for fractions with positive denominators; products stay below 2^128 under the input limits.
fn lt(x: Q, y: Q) -> bool {
    x.0 * y.1 < y.0 * x.1
}
fn le(x: Q, y: Q) -> bool {
    x.0 * y.1 <= y.0 * x.1
}
fn qmax(x: Q, y: Q) -> Q {
    if lt(x, y) { y } else { x }
}
fn qmin(x: Q, y: Q) -> Q {
    if lt(y, x) { y } else { x }
}

/// Decide ML(V) >= a/b exactly. Errors on empty V, zero speeds, speeds above MAX_SPEED, or b = 0 / b too large.
pub fn ge(v: &[u64], a: u64, b: u64) -> Result<bool, String> {
    if v.is_empty() || v.iter().any(|&x| x == 0) {
        return Err("V must be a nonempty set of positive integers".into());
    }
    if v.iter().any(|&x| x > MAX_SPEED) {
        return Err(format!("speed exceeds MAX_SPEED = {}", MAX_SPEED));
    }
    if b == 0 {
        return Err("zero denominator".into());
    }
    if b > (1u64 << 41) {
        return Err("threshold denominator exceeds 2^41".into());
    }
    if a == 0 {
        return Ok(true);
    }
    // ML <= 1/2 always, so a/b > 1/2 fails.
    if 2 * (a as u128) > b as u128 {
        return Ok(false);
    }
    let (a, b) = (a as u128, b as u128);
    let mut vs = v.to_vec();
    vs.sort_unstable();
    vs.dedup();
    // current intersection, sorted disjoint closed intervals
    let mut cur: Vec<(Q, Q)> = vec![((0, 1), (1, 1))];
    for &x in &vs {
        let x = x as u128;
        let den = x * b;
        let mut next: Vec<(Q, Q)> = Vec::new();
        let (mut i, mut j) = (0usize, 0usize);
        while i < cur.len() && (j as u128) < x {
            let jj = j as u128;
            let ulo: Q = (jj * b + a, den);
            let uhi: Q = ((jj + 1) * b - a, den);
            let lo = qmax(cur[i].0, ulo);
            let hi = qmin(cur[i].1, uhi);
            if le(lo, hi) {
                next.push((lo, hi));
            }
            if lt(cur[i].1, uhi) {
                i += 1;
            } else {
                j += 1;
            }
        }
        if next.is_empty() {
            return Ok(false);
        }
        cur = next;
    }
    Ok(!cur.is_empty())
}

/// Exact ML(V) as a reduced fraction, by bisection on `ge` and rounding to the unique fraction of
/// denominator <= 2 max V. Returns an error on invalid input.
pub fn ml(v: &[u64]) -> Result<(u64, u64), String> {
    if v.is_empty() || v.iter().any(|&x| x == 0) {
        return Err("V must be a nonempty set of positive integers".into());
    }
    let mx = *v.iter().max().unwrap();
    if mx > MAX_SPEED {
        return Err(format!("speed exceeds MAX_SPEED = {}", MAX_SPEED));
    }
    let d: u128 = 2 * mx as u128; // bound on the reduced denominator of ML
    let big_q: u128 = 1u128 << 40;
    // 1/Q < 1/D^2 because D <= 2^19 < 2^20.
    let mut lo: u128 = 0; // ge(lo/Q) true
    let mut hi: u128 = big_q / 2 + 1; // ge(hi/Q) false (> 1/2)
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if ge(v, mid as u64, big_q as u64)? {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    // ML in [lo/Q, (lo+1)/Q): find the smallest q <= D with a fraction p/q in that interval
    for q in 1..=d {
        let p = (lo * q + big_q - 1) / big_q; // ceil(lo q / Q)
        if p * big_q < (lo + 1) * q {
            let g = gcd128(p, q).max(1);
            return Ok(((p / g) as u64, (q / g) as u64));
        }
    }
    Err("internal error: no fraction of denominator <= 2 max V in the bracket".into())
}
