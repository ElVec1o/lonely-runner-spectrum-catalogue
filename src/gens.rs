//! Generators of families whose ML value is given by a formula, and the K(n) table.
//!
//! Theorem V (Bonfioli, one-entry paper, doi:10.5281/zenodo.24531020; Lean `theoremV`, `theoremV_tight_iff`
//! in Sext6/Gap/Value.lean of doi:10.5281/zenodo.24531012): for N >= 2, N < 2r, r <= N, m >= 2 and
//! V = {1,...,N} \ {r} u {m r}, with beta the least integer >= N+1-r that is coprime to r,
//!     ML(V) = max( 1/(N+1), m/(m r + beta) ),
//! and ML(V) = 1/(N+1) iff m (N+1-r) <= beta.

use crate::{gcd_u64, reduce, Ratio};

/// beta(N, r): least integer b >= N+1-r with gcd(b, r) = 1.
pub fn beta(n: u64, r: u64) -> u64 {
    let mut b = n + 1 - r;
    while gcd_u64(b, r) != 1 {
        b += 1;
    }
    b
}

/// The set {1..N} \ {r} u {m r} (sorted).
pub fn theorem_v_set(n: u64, r: u64, m: u64) -> Vec<u64> {
    let mut v: Vec<u64> = (1..=n).filter(|&x| x != r).collect();
    v.push(m * r);
    v.sort_unstable();
    v
}

/// The value max(1/(N+1), m/(m r + beta)) of Theorem V, reduced.
pub fn theorem_v_value(n: u64, r: u64, m: u64) -> Ratio {
    let b = beta(n, r);
    let (a1, d1) = (1u64, n + 1);
    let (a2, d2) = (m, m * r + b);
    if a1 * d2 >= a2 * d1 { reduce((a1, d1)) } else { reduce((a2, d2)) }
}

/// Theorem V tightness criterion: m (N+1-r) <= beta.
pub fn theorem_v_tight(n: u64, r: u64, m: u64) -> bool {
    m * (n + 1 - r) <= beta(n, r)
}

/// Kravitz set [n-1] u {n s}, n >= 2: ML = s/(n s + 1) (Kravitz, Theorem 5.1; Lean `kravitz_5_1`).
pub fn kravitz_set(n: u64, s: u64) -> Vec<u64> {
    let mut v: Vec<u64> = (1..n).collect();
    v.push(n * s);
    v
}

/// One row of the K(n) table: the maximal "excess" over the Theorem V one-entry sets.
/// Definition (as in the table description): for n/2 < r <= n put s = n+1-r, beta = beta(n, r), and over
/// all integers m >= 2 with m(s-1) < beta < m s, the excess is (beta - m(s-1)) / gcd(m, beta).
/// K(n) = max(1, largest excess). The maximiser reported is the earliest in the order r ascending, m ascending.
/// For such (r, m) the set V = {1..n}\{r} u {m r} has ML(V) = m/(m r + beta) = P/Q in lowest terms
/// with Q - n P equal to the excess (because Q - n P = (m r + beta - n m)/g = (beta - m(s-1))/g).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KRow {
    pub n: u64,
    pub k: u64,
    /// (r, m, beta) of the earliest maximiser with excess = k, or None if no admissible (r, m) exists.
    pub arg: Option<(u64, u64, u64)>,
}

pub fn k_of(n: u64) -> KRow {
    let mut best: u64 = 0;
    let mut arg = None;
    let mut r = n / 2 + 1;
    while r <= n {
        let s = n + 1 - r;
        let b = beta(n, r);
        // m >= 2, m s > b  and  m (s-1) < b
        let mlo = std::cmp::max(2, b / s + 1);
        let mhi = if s == 1 { mlo } else { (b - 1) / (s - 1) };
        let mut m = mlo;
        while m <= mhi {
            if m * (s - 1) < b && b < m * s {
                let g = gcd_u64(m, b);
                let ex = (b - m * (s - 1)) / g;
                if ex > best {
                    best = ex;
                    arg = Some((r, m, b));
                }
            }
            m += 1;
        }
        r += 1;
    }
    KRow { n, k: best.max(1), arg }
}
