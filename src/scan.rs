//! Exhaustive window scans: all primitive n-subsets {a_1 < ... < a_n} of [1, H] (gcd = 1),
//! reporting every set with ML(V) <= cap (exact value by the candidate-times method, with an early
//! abort as soon as a candidate time proves ML > cap).
//!
//! This uses Algorithm A's candidate set (with the symmetry t -> 1-t, so 0 < k <= L/2); every reported
//! set is re-evaluated by the full Algorithm A and by Algorithm B in the catalogue builder.

use crate::{gcd_u64, Ratio};

#[derive(Debug, Default, Clone)]
pub struct ScanResult {
    pub n: usize,
    pub h: u64,
    /// number of primitive n-subsets of [1,H] enumerated
    pub sets: u64,
    /// (set, exact ML) for each set with ML <= cap
    pub hits: Vec<(Vec<u64>, Ratio)>,
}

/// Some(ML) if ML(V) <= cap (cap = cn/cd), else None.
fn ml_capped(v: &[u64], sums: &mut Vec<u64>, cn: u64, cd: u64) -> Option<Ratio> {
    sums.clear();
    for i in 0..v.len() {
        for j in i..v.len() {
            sums.push(v[i] + v[j]);
        }
    }
    sums.sort_unstable();
    sums.dedup();
    let (mut bn, mut bd): (u64, u64) = (0, 1);
    for &l in sums.iter() {
        for k in 1..=l / 2 {
            let mut m = l;
            let mut dead = false;
            for &x in v.iter().rev() {
                let r = (x * k) % l;
                let d = if r < l - r { r } else { l - r };
                if d < m {
                    m = d;
                    if m * bd <= bn * l {
                        dead = true;
                        break;
                    }
                }
            }
            if dead {
                continue;
            }
            // m/l strictly beats the incumbent
            bn = m;
            bd = l;
            if bn * cd > cn * bd {
                return None; // exceeds the cap
            }
        }
    }
    let g = gcd_u64(bn, bd).max(1);
    Some((bn / g, bd / g))
}

/// Enumerate primitive n-subsets of [1,H] and collect those with ML <= cn/cd.
pub fn scan(n: usize, h: u64, cn: u64, cd: u64) -> ScanResult {
    let mut res = ScanResult { n, h, sets: 0, hits: Vec::new() };
    let mut cur: Vec<u64> = Vec::with_capacity(n);
    let mut sums: Vec<u64> = Vec::new();
    rec(&mut cur, 0, n, h, 0, cn, cd, &mut res, &mut sums);
    res
}

#[allow(clippy::too_many_arguments)]
fn rec(cur: &mut Vec<u64>, last: u64, n: usize, h: u64, g: u64, cn: u64, cd: u64, res: &mut ScanResult, sums: &mut Vec<u64>) {
    if cur.len() == n {
        if g == 1 {
            res.sets += 1;
            if let Some(val) = ml_capped(cur, sums, cn, cd) {
                res.hits.push((cur.clone(), val));
            }
        }
        return;
    }
    let remaining = (n - cur.len()) as u64;
    let mut x = last + 1;
    while x + remaining - 1 <= h {
        cur.push(x);
        rec(cur, x, n, h, gcd_u64(g, x), cn, cd, res, sums);
        cur.pop();
        x += 1;
    }
}
