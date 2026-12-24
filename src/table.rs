//! Reading and re-verifying the catalogue tables (tab-separated files with a header line).
//!
//! `verify_file` re-checks every row of a table with BOTH algorithms, the witness time, the family
//! formula (where the header says the row comes from a formula) and, where a certificate file is named,
//! the certificate. Any failing row is reported; nothing is silently skipped.

use crate::{algo_a, algo_b, cert, fmt_ratio, gens, min_dist_at, parse_ratio, parse_speeds, reduce, Ratio};
use std::collections::HashMap;
use std::path::Path;

pub struct Table {
    pub header: Vec<String>,
    pub rows: Vec<Vec<String>>,
}

impl Table {
    pub fn read(path: &Path) -> Result<Table, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path.display(), e))?;
        let mut lines = text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#'));
        let header: Vec<String> = lines.next().ok_or("empty table")?.split('\t').map(|s| s.to_string()).collect();
        let mut rows = Vec::new();
        for (i, l) in lines.enumerate() {
            let f: Vec<String> = l.split('\t').map(|s| s.to_string()).collect();
            if f.len() != header.len() {
                return Err(format!("{}: row {} has {} fields, header has {}", path.display(), i + 1, f.len(), header.len()));
            }
            rows.push(f);
        }
        Ok(Table { header, rows })
    }
    pub fn col(&self, name: &str) -> Option<usize> {
        self.header.iter().position(|h| h == name)
    }
}

#[derive(Debug, Default)]
pub struct Report {
    pub rows: usize,
    pub ok: usize,
    pub failures: Vec<String>,
}

fn parse_t(s: &str) -> Result<Ratio, String> {
    parse_ratio(s)
}

/// Verify one explicit set against a claimed value with A, B and the witness time. Returns (value, witness_t, n_maximisers).
pub fn check_set(v: &[u64], claimed: Ratio) -> Result<(Ratio, Ratio, usize), String> {
    let a = algo_a::ml(v)?;
    let b = algo_b::ml(v)?;
    if a.value != b {
        return Err(format!("A = {} but B = {}", fmt_ratio(a.value), fmt_ratio(b)));
    }
    if a.value != reduce(claimed) || a.value != claimed {
        return Err(format!("claimed {} but crate gives {} (claimed must be in lowest terms)", fmt_ratio(claimed), fmt_ratio(a.value)));
    }
    let md = min_dist_at(v, a.witness)?;
    if md != a.value {
        return Err(format!("witness t = {} has min distance {} not {}", fmt_ratio(a.witness), fmt_ratio(md), fmt_ratio(a.value)));
    }
    if !algo_b::ge(v, a.value.0, a.value.1)? {
        return Err("B: ge(ML) is false".into());
    }
    // just above ML must fail: ML + 1/(4 D^2) with D = 2 max V (a threshold strictly above ML, below the next candidate)
    let d = 2 * *v.iter().max().unwrap();
    let (p, q) = a.value;
    // (p/q) + 1/(2 q d)  =  (2 d p + 1) / (2 q d)
    let (ua, ub) = (2 * d * p + 1, 2 * q * d);
    if algo_b::ge(v, ua, ub)? {
        return Err("B: ge(ML + 1/(2 q D)) is true".into());
    }
    Ok((a.value, a.witness, a.n_maximisers))
}

/// Verify every row of a catalogue table. `root` is the repository root (for certificate paths).
pub fn verify_file(path: &Path, root: &Path) -> Result<Report, String> {
    let t = Table::read(path)?;
    let mut rep = Report::default();
    let c_speeds = t.col("speeds");
    let c_ml = t.col("ml");
    let c_id = t.col("id").or(t.col("n")).unwrap_or(0);
    let c_wit = t.col("witness_t");
    let c_nmax = t.col("n_maximisers");
    let c_cert = t.col("cert");
    let c_label = t.col("value_label");
    let kmode = t.col("K").is_some() && t.col("speeds").is_none();
    let mut seen: HashMap<String, usize> = HashMap::new();
    for row in &t.rows {
        rep.rows += 1;
        let id = row[c_id].clone();
        let res: Result<(), String> = (|| {
            if let Some(l) = c_label {
                if !["LEAN", "TWO-IMPL", "LITERATURE"].contains(&row[l].as_str()) {
                    return Err(format!("bad value_label '{}'", row[l]));
                }
            }
            if kmode {
                return verify_k_row(&t, row);
            }
            let cs = c_speeds.ok_or("table has no speeds column")?;
            let cm = c_ml.ok_or("table has no ml column")?;
            let v = parse_speeds(&row[cs].replace(',', " "))?;
            let claimed = parse_t(&row[cm])?;
            if let Some(cn) = t.col("n") {
                let n: usize = row[cn].parse().map_err(|_| "bad n")?;
                if n != v.len() {
                    return Err(format!("n = {} but {} speeds", n, v.len()));
                }
            }
            let key = row[cs].clone();
            if let Some(prev) = seen.insert(key.clone(), rep.rows) {
                if t.col("N").is_none() {
                    return Err(format!("duplicate set (also row {})", prev));
                }
            }
            let (val, wit, nmax) = check_set(&v, claimed)?;
            if let Some(cw) = c_wit {
                if parse_t(&row[cw])? != wit {
                    return Err(format!("witness_t column {} differs from {}", row[cw], fmt_ratio(wit)));
                }
            }
            if let Some(cn) = c_nmax {
                if row[cn].parse::<usize>().map_err(|_| "bad n_maximisers")? != nmax {
                    return Err("n_maximisers differs".into());
                }
            }
            // family formula rows
            if let (Some(cn), Some(cr), Some(cmm), Some(cb)) = (t.col("N"), t.col("r"), t.col("m"), t.col("beta")) {
                let (n, r, m): (u64, u64, u64) = (row[cn].parse().map_err(|_| "bad N")?, row[cr].parse().map_err(|_| "bad r")?, row[cmm].parse().map_err(|_| "bad m")?);
                if !(2 <= n && n < 2 * r && r <= n && m >= 2) {
                    return Err("Theorem V hypotheses fail".into());
                }
                if gens::theorem_v_set(n, r, m) != crate::normalise(&v) {
                    return Err("speeds are not {1..N}\\{r} u {m r}".into());
                }
                if row[cb].parse::<u64>().map_err(|_| "bad beta")? != gens::beta(n, r) {
                    return Err("beta column wrong".into());
                }
                if gens::theorem_v_value(n, r, m) != val {
                    return Err(format!("Theorem V formula gives {} but the crate gives {}", fmt_ratio(gens::theorem_v_value(n, r, m)), fmt_ratio(val)));
                }
                if let Some(ct) = t.col("tight") {
                    let tight = val == (1, n + 1);
                    if (row[ct] == "yes") != tight || (gens::theorem_v_tight(n, r, m) != tight) {
                        return Err("tight column or criterion inconsistent".into());
                    }
                }
            }
            if let Some(cc) = c_cert {
                if row[cc] != "-" {
                    let txt = std::fs::read_to_string(root.join(&row[cc])).map_err(|e| format!("certificate {}: {}", row[cc], e))?;
                    let c = cert::Cert::parse(&txt)?;
                    if c.v != crate::normalise(&v) || (c.p, c.q) != val {
                        return Err("certificate is for a different set or value".into());
                    }
                    c.check().map_err(|e| format!("certificate check: {}", e))?;
                }
            }
            Ok(())
        })();
        match res {
            Ok(()) => rep.ok += 1,
            Err(e) => rep.failures.push(format!("{}: {}", id, e)),
        }
    }
    Ok(rep)
}

fn verify_k_row(t: &Table, row: &[String]) -> Result<(), String> {
    let g = |name: &str| -> Result<String, String> { Ok(row[t.col(name).ok_or(format!("missing column {}", name))?].clone()) };
    let n: u64 = g("n")?.parse().map_err(|_| "bad n")?;
    let k: u64 = g("K")?.parse().map_err(|_| "bad K")?;
    let kr = gens::k_of(n);
    if kr.k != k {
        return Err(format!("K = {} but the definition gives {}", k, kr.k));
    }
    match kr.arg {
        None => {
            if g("r")? != "-" {
                return Err("r should be '-'".into());
            }
            Ok(())
        }
        Some((r, m, b)) => {
            if g("r")? != r.to_string() || g("m")? != m.to_string() || g("beta")? != b.to_string() {
                return Err("r, m, beta columns differ from the definition".into());
            }
            let v = gens::theorem_v_set(n, r, m);
            let claimed = parse_t(&g("ml")?)?;
            let (val, _, _) = check_set(&v, claimed)?;
            let kappa = val.1 - n * val.0;
            if kappa != k {
                return Err(format!("denominator - n * numerator = {} but K = {}", kappa, k));
            }
            Ok(())
        }
    }
}
