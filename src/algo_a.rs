//! Algorithm A: exact ML by candidate times.
//!
//! Fact used: a global maximum of t -> min_v ||t v|| is attained at some t = k/L with L = v + w for
//! v, w in V (v = w allowed) and 0 <= k < L. We evaluate EVERY numerator k for every distinct sum L
//! (no gcd filter, no symmetry shortcut) with integer arithmetic only, and keep the best value m/L.
//! The result is reduced to lowest terms. The list of all maximisers in (0, 1/2] is returned.
//!
//! The `Fault` parameter exists only to let the test suite inject known bugs (see tests/regression.rs):
//! a variant that keeps only numerators coprime to L (the bug behind a retracted value in 2026-10)
//! and a variant that forgets to reduce the fraction.

use crate::{gcd_u64, normalise, Ratio, MAX_SPEED};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    None,
    /// BUG for tests: only numerators k with gcd(k, L) = 1.
    CoprimeNumeratorOnly,
    /// BUG for tests: return the best m/L as found, not reduced.
    NoReduce,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MlA {
    /// ML(V) = num/den (lowest terms unless Fault::NoReduce was injected).
    pub value: Ratio,
    /// Smallest maximiser t in (0, 1/2], reduced.
    pub witness: Ratio,
    /// Number of distinct maximisers t in (0, 1/2].
    pub n_maximisers: usize,
}

fn check_input(v: &[u64]) -> Result<(), String> {
    if v.is_empty() {
        return Err("empty set".into());
    }
    for &x in v {
        if x == 0 {
            return Err("speeds must be positive".into());
        }
        if x > MAX_SPEED {
            return Err(format!("speed {} exceeds MAX_SPEED = {}", x, MAX_SPEED));
        }
    }
    Ok(())
}

/// Exact ML(V) by Algorithm A.
pub fn ml(v: &[u64]) -> Result<MlA, String> {
    ml_with(v, Fault::None)
}

pub fn ml_with(v: &[u64], fault: Fault) -> Result<MlA, String> {
    check_input(v)?;
    let v = normalise(v);
    let mut sums: Vec<u64> = Vec::new();
    for i in 0..v.len() {
        for j in i..v.len() {
            sums.push(v[i] + v[j]);
        }
    }
    sums.sort_unstable();
    sums.dedup();
    // incumbent bn/bd; maximisers as reduced fractions in (0, 1/2]
    let (mut bn, mut bd): (u64, u64) = (0, 1);
    let mut maxi: Vec<Ratio> = Vec::new();
    for &l in &sums {
        for k in 0..l {
            if fault == Fault::CoprimeNumeratorOnly && gcd_u64(k, l) != 1 {
                continue;
            }
            let mut m = l; // minimum distance in units of 1/l
            let mut worse = false;
            for &x in &v {
                let r = (x * k) % l;
                let d = if r < l - r { r } else { l - r };
                if d < m {
                    m = d;
                    if m * bd < bn * l {
                        worse = true; // strictly below the incumbent: can neither tie nor beat it
                        break;
                    }
                }
            }
            if worse || m == 0 {
                continue;
            }
            let cmp = (m * bd).cmp(&(bn * l));
            if cmp == std::cmp::Ordering::Greater {
                bn = m;
                bd = l;
                maxi.clear();
            }
            if m * bd == bn * l {
                let kk = if k <= l - k { k } else { l - k };
                if kk > 0 {
                    let g = gcd_u64(kk, l);
                    maxi.push((kk / g, l / g));
                }
            }
        }
    }
    maxi.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)));
    maxi.dedup();
    let value = if fault == Fault::NoReduce {
        (bn, bd)
    } else {
        let g = gcd_u64(bn, bd).max(1);
        (bn / g, bd / g)
    };
    let witness = *maxi.get(0).ok_or("internal error: no maximiser found")?;
    Ok(MlA { value, witness, n_maximisers: maxi.len() })
}
