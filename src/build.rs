//! Catalogue builder: regenerates data/*.tsv and certs/*.cert. Every row is checked by Algorithm A
//! and Algorithm B before it is written; a set that fails is not written and is reported on stderr.

use crate::table::check_set;
use crate::{cert, fmt_ratio, fmt_speeds, gens, normalise, scan, Ratio};
use std::fmt::Write as _;
use std::path::Path;

const LEAN_V: &str = "theoremV: lean/LRSpectrumFull/Sext6/Gap/Value.lean, repo ElVec1o/lonely-runner-near-tight-lean, doi:10.5281/zenodo.24531012";
const LEAN_K: &str = "kravitz_5_1: lean/LRSpectrumFull/Sext6/Gap/KStarCorB.lean, repo ElVec1o/lonely-runner-near-tight-lean, doi:10.5281/zenodo.24531012";
const LEAN_VT: &str = "theoremV and theoremV_tight_iff: lean/LRSpectrumFull/Sext6/Gap/Value.lean, repo ElVec1o/lonely-runner-near-tight-lean, doi:10.5281/zenodo.24531012";
const LEAN_V1: &str = "V1_isML: lean/LRSpectrumFull/LonelyNPWindow.lean, repo ElVec1o/lonely-runner-tight-sets, doi:10.5281/zenodo.25553522";
const LEAN_V2: &str = "V2_isML: lean/LRSpectrumFull/LonelyNPWindow.lean, repo ElVec1o/lonely-runner-tight-sets, doi:10.5281/zenodo.25553522";

/// If the set is covered by a public Lean theorem, return its reference. The Lean statements were read at source.
pub fn lean_ref(v: &[u64]) -> Option<String> {
    let v = normalise(v);
    let n = v.len() as u64;
    if v == [1, 5, 6, 11, 16, 17] {
        return Some(LEAN_V1.into());
    }
    if v == [1, 2, 3, 4, 5, 7, 18] {
        return Some(LEAN_V2.into());
    }
    // Kravitz: [n-1] u {n s}, n >= 3 (Lean: k = n-2 >= 1)
    if n >= 3 {
        let mx = *v.last().unwrap();
        if v[..v.len() - 1].iter().copied().eq(1..n) && mx % n == 0 && mx / n >= 1 {
            return Some(LEAN_K.into());
        }
    }
    // Theorem V: v = [N]\{r} u {m r}, N = |v|, N < 2r <= 2N, m >= 2
    if n >= 2 {
        let mx = *v.last().unwrap();
        for r in (n / 2 + 1)..=n {
            if mx % r == 0 && mx / r >= 2 && gens::theorem_v_set(n, r, mx / r) == v {
                return Some(LEAN_V.into());
            }
        }
    }
    None
}

fn row_label(v: &[u64]) -> (String, String) {
    if let Some(r) = lean_ref(v) {
        return ("LEAN".into(), r);
    }
    if normalise(v) == [1, 3, 4, 5, 7, 13, 18] {
        return (
            "LITERATURE".into(),
            "value stated in the introduction of Fan and Sun, arXiv:2306.10417, as quoted in Bonfioli, tight-sets paper, Proposition windowfail (doi:10.5281/zenodo.25553522); the original was not re-read for this release".into(),
        );
    }
    ("TWO-IMPL".into(), "algorithms A and B of this crate agree".into())
}

fn write_cert(root: &Path, id: &str, v: &[u64]) -> Result<String, String> {
    let c = cert::make(v)?;
    c.check()?;
    let rel = format!("certs/{}.cert", id);
    std::fs::write(root.join(&rel), c.to_text()).map_err(|e| e.to_string())?;
    Ok(rel)
}

/// Tight sets (ML = 1/(n+1)) for n = 1..13 that this catalogue lists.
pub fn t1_sets() -> Vec<(u64, Vec<u64>)> {
    let mut out: Vec<(u64, Vec<u64>)> = Vec::new();
    for n in 1..=13u64 {
        out.push((n, (1..=n).collect()));
    }
    out.push((4, vec![1, 3, 4, 7]));
    out.push((5, vec![1, 3, 4, 5, 9]));
    out.push((7, vec![1, 2, 3, 4, 5, 7, 12]));
    out.push((7, vec![1, 4, 5, 6, 7, 11, 13]));
    let mut s13: Vec<u64> = (1..=11).collect();
    s13.extend([13, 24]);
    out.push((13, s13));
    out.sort();
    out
}

pub fn build_t1(root: &Path, dropped: &mut Vec<String>) -> Result<usize, String> {
    let mut s = String::from("id\tn\tspeeds\tml\twitness_t\tn_maximisers\tvalue_label\tvalue_ref\tcrate_check\tcert\tsource_of_set\n");
    let mut count = 0usize;
    let mut per_n: std::collections::BTreeMap<u64, usize> = Default::default();
    for (n, v) in t1_sets() {
        let claimed: Ratio = (1, n + 1);
        match check_set(&v, claimed) {
            Ok((val, wit, nmax)) => {
                let k = per_n.entry(n).or_insert(0);
                *k += 1;
                let id = format!("T1-{:02}-{}", n, k);
                let cert = write_cert(root, &id, &v)?;
                let (lab, rf) = row_label(&v);
                let src = if v == (1..=n).collect::<Vec<_>>() {
                    "the interval {1..n}".to_string()
                } else if n >= 3 && gens::theorem_v_set(n, n - 1, 2) == v {
                    "Theorem V with r = n-1, m = 2 (Goddyn-Wong type)".to_string()
                } else {
                    "sporadic set listed in the census remark of the tight-sets paper (doi:10.5281/zenodo.25553522)".to_string()
                };
                writeln!(s, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\tA=B;witness;ge\t{}\t{}", id, n, fmt_speeds(&v), fmt_ratio(val), fmt_ratio(wit), nmax, lab, rf, cert, src).unwrap();
                count += 1;
            }
            Err(e) => dropped.push(format!("T1 n={} {:?}: {}", n, v, e)),
        }
    }
    std::fs::write(root.join("data/T1_tight.tsv"), s).map_err(|e| e.to_string())?;
    Ok(count)
}

/// (n, H) windows of the tight-sets paper, Table 1.
pub const WINDOWS: [(usize, u64); 7] = [(2, 300), (3, 300), (4, 150), (5, 75), (6, 52), (7, 34), (8, 24)];
/// number of primitive n-subsets of [1,H] listed in that table
pub const WINDOW_COUNTS: [u64; 7] = [27_397, 3_717_040, 18_794_451, 16_767_916, 20_115_725, 5_359_838, 734_975];

pub struct T2Out {
    pub rows: usize,
    pub log: String,
}

pub fn build_t2(root: &Path, dropped: &mut Vec<String>, only_n: Option<usize>) -> Result<T2Out, String> {
    let mut s = String::from("id\tn\theight\tspeeds\tml\twitness_t\tn_maximisers\tvalue_label\tvalue_ref\tcrate_check\tcert\n");
    let mut log = String::new();
    let mut rows = 0usize;
    let t1: Vec<(u64, Vec<u64>)> = t1_sets();
    for (idx, &(n, h)) in WINDOWS.iter().enumerate() {
        if let Some(o) = only_n {
            if o != n {
                continue;
            }
        }
        let cap: Ratio = (2, 2 * n as u64 + 1);
        let t0 = std::time::Instant::now();
        let res = scan::scan(n, h, cap.0, cap.1);
        let tn1: Ratio = (1, n as u64 + 1);
        // sanity: counts, no value below 1/(n+1), every tight hit is in T1
        let count_ok = res.sets == WINDOW_COUNTS[idx];
        let below = res.hits.iter().filter(|(_, m)| m.0 * tn1.1 < tn1.0 * m.1).count();
        let tight_hits: Vec<&(Vec<u64>, Ratio)> = res.hits.iter().filter(|(_, m)| *m == tn1).collect();
        let tight_missing = tight_hits.iter().filter(|(v, _)| !t1.iter().any(|(nn, w)| *nn == n as u64 && w == v)).count();
        let t1_in_window = t1.iter().filter(|(nn, w)| *nn == n as u64 && *w.last().unwrap() <= h).count();
        let tight_found = tight_hits.len();
        writeln!(
            log,
            "n={} H={} sets_enumerated={} (paper table: {}) count_match={} hits(ML<=2/(2n+1))={} below_1/(n+1)={} tight_found={} T1_sets_inside_window={} tight_not_in_T1={} seconds={}",
            n, h, res.sets, WINDOW_COUNTS[idx], count_ok, res.hits.len(), below, tight_found, t1_in_window, tight_missing, t0.elapsed().as_secs()
        )
        .unwrap();
        if !count_ok || below > 0 || tight_missing > 0 || tight_found != t1_in_window {
            log.push_str("ALARM: see line above\n");
        }
        // second value = least value above 1/(n+1)
        let mut above: Vec<&(Vec<u64>, Ratio)> = res.hits.iter().filter(|(_, m)| m.0 * tn1.1 > tn1.0 * m.1).collect();
        above.sort_by(|a, b| (a.1 .0 * b.1 .1).cmp(&(b.1 .0 * a.1 .1)).then(a.0.cmp(&b.0)));
        if above.is_empty() {
            writeln!(log, "n={}: no value in (1/(n+1), 2/(2n+1)] in the window", n).unwrap();
            continue;
        }
        let g = above[0].1;
        let mut k = 0;
        for (v, m) in above.iter().filter(|(_, m)| *m == g) {
            match check_set(v, *m) {
                Ok((val, wit, nmax)) => {
                    k += 1;
                    let id = format!("T2-{:02}-{}", n, k);
                    let cert = write_cert(root, &id, v)?;
                    let (lab, rf) = row_label(v);
                    writeln!(s, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\tA=B;witness;ge\t{}", id, n, h, fmt_speeds(v), fmt_ratio(val), fmt_ratio(wit), nmax, lab, rf, cert).unwrap();
                    rows += 1;
                }
                Err(e) => dropped.push(format!("T2 n={} {:?}: {}", n, v, e)),
            }
        }
        writeln!(log, "n={}: second value {} attained by {} sets in the window", n, fmt_ratio(g), k).unwrap();
    }
    if only_n.is_none() {
        std::fs::write(root.join("data/T2_second_value.tsv"), s).map_err(|e| e.to_string())?;
    }
    Ok(T2Out { rows, log })
}

pub const T3_NMAX: u64 = 60;
pub const T3_MMAX: u64 = 12;

pub fn build_t3(root: &Path, dropped: &mut Vec<String>) -> Result<usize, String> {
    let mut s = String::from("id\tN\tr\tm\tbeta\tspeeds\tml\ttight\twitness_t\tvalue_label\tvalue_ref\tcrate_check\n");
    let mut rows = 0usize;
    for n in 2..=T3_NMAX {
        for r in (n / 2 + 1)..=n {
            for m in 2..=T3_MMAX {
                let v = gens::theorem_v_set(n, r, m);
                let val = gens::theorem_v_value(n, r, m);
                match check_set(&v, val) {
                    Ok((val, wit, _)) => {
                        let tight = if val == (1, n + 1) { "yes" } else { "no" };
                        writeln!(s, "T3-{}-{}-{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\tLEAN\t{}\tA=B;witness;ge;formula", n, r, m, n, r, m, gens::beta(n, r), fmt_speeds(&v), fmt_ratio(val), tight, fmt_ratio(wit), LEAN_VT).unwrap();
                        rows += 1;
                    }
                    Err(e) => dropped.push(format!("T3 N={} r={} m={}: {}", n, r, m, e)),
                }
            }
        }
    }
    std::fs::write(root.join("data/T3_theorem_v.tsv"), s).map_err(|e| e.to_string())?;
    Ok(rows)
}

pub fn build_t4(root: &Path, dropped: &mut Vec<String>) -> Result<usize, String> {
    let mut s = String::from("n\tK\tr\tm\tbeta\tml\tcrate_check\n");
    let mut rows = 0usize;
    for n in 3..=211u64 {
        let kr = gens::k_of(n);
        match kr.arg {
            None => {
                writeln!(s, "{}\t{}\t-\t-\t-\t-\tdefinition only: no admissible (r,m); K = 1 by convention", n, kr.k).unwrap();
                rows += 1;
            }
            Some((r, m, b)) => {
                let v = gens::theorem_v_set(n, r, m);
                let val = gens::theorem_v_value(n, r, m);
                match check_set(&v, val) {
                    Ok((val, _, _)) => {
                        if val.1 - n * val.0 != kr.k {
                            dropped.push(format!("T4 n={}: kappa {} != K {}", n, val.1 - n * val.0, kr.k));
                            continue;
                        }
                        writeln!(s, "{}\t{}\t{}\t{}\t{}\t{}\tA=B;witness;ge;kappa", n, kr.k, r, m, b, fmt_ratio(val)).unwrap();
                        rows += 1;
                    }
                    Err(e) => dropped.push(format!("T4 n={}: {}", n, e)),
                }
            }
        }
    }
    std::fs::write(root.join("data/T4_K.tsv"), s).map_err(|e| e.to_string())?;
    Ok(rows)
}
