//! Certificates in the shape of the Lean lemma `LonelyNP.isML_of_check`
//! (lean/LRSpectrumFull/LonelyNPWindow.lean of the tight-sets repository, doi:10.5281/zenodo.25553522).
//!
//! A certificate for "ML(V) = p/q" consists of
//!   * V (nonempty set of positive integers), p, q with 0 < p and 2p <= q;
//!   * a witness (v, s): v in V, s < v, such that `verify p q v s w` holds for every w in V, where
//!       verify p q v s w  :=  p (q v) <= q r  and  q r <= (q - p)(q v),   r = ((s q + p) w) mod (q v)
//!     (the time t = (s + p/q)/v then has ||t w|| >= p/q for every w);
//!   * a bound C with v + w <= C for all v, w in V;
//!   * the exhaustive check `hchk`: for every c <= C and b <= c with p c < q b and 2 b <= c, and for
//!     every v in V and s < v, some w in V has `verify b c v s w` false.
//! By the Lean theorem these data imply ML(V) = p/q for the real maximum loneliness. The checker below
//! re-runs exactly these integer tests; it uses neither Algorithm A nor Algorithm B and does not trust
//! the program that produced the certificate.
//!
//! Text format (one item per line, `#` starts a comment):
//!   lonely-certificate 1
//!   V 1 5 6 11 16 17
//!   value 5/33
//!   witness_v 16
//!   witness_s 11
//!   C 34

use crate::{algo_a, fmt_speeds, normalise};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cert {
    pub v: Vec<u64>,
    pub p: u64,
    pub q: u64,
    pub wv: u64,
    pub ws: u64,
    pub c: u64,
}

/// The integer test `verify` of the Lean development (u128 arithmetic; inputs bounded by the callers).
pub fn verify(p: u64, q: u64, v: u64, s: u64, w: u64) -> bool {
    let (p, q, v, s, w) = (p as u128, q as u128, v as u128, s as u128, w as u128);
    let qv = q * v;
    let r = ((s * q + p) * w) % qv;
    p * qv <= q * r && q * r <= (q - p) * qv
}

/// Build a certificate for V (value from Algorithm A; witness by exhaustive search over (v, s) with the integer test).
pub fn make(v: &[u64]) -> Result<Cert, String> {
    let v = normalise(v);
    let a = algo_a::ml(&v)?;
    let (p, q) = a.value;
    if 2 * p > q {
        return Err("internal error: value above 1/2".into());
    }
    for &x in &v {
        for s in 0..x {
            if v.iter().all(|&w| verify(p, q, x, s, w)) {
                let c = 2 * v.iter().max().unwrap();
                return Ok(Cert { v, p, q, wv: x, ws: s, c });
            }
        }
    }
    Err("no witness (v, s) found: value or algorithm inconsistent".into())
}

impl Cert {
    pub fn to_text(&self) -> String {
        format!(
            "lonely-certificate 1\nV {}\nvalue {}/{}\nwitness_v {}\nwitness_s {}\nC {}\n",
            self.v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "),
            self.p,
            self.q,
            self.wv,
            self.ws,
            self.c
        )
    }

    pub fn parse(text: &str) -> Result<Cert, String> {
        let (mut v, mut p, mut q, mut wv, mut ws, mut c) = (None, None, None, None, None, None);
        let mut header = false;
        for line in text.lines() {
            let line = line.split('#').next().unwrap().trim();
            if line.is_empty() {
                continue;
            }
            let mut it = line.split_whitespace();
            let key = it.next().unwrap();
            let rest: Vec<&str> = it.collect();
            let num = |s: &str| s.parse::<u64>().map_err(|_| format!("bad integer '{}'", s));
            match key {
                "lonely-certificate" => {
                    if rest != ["1"] {
                        return Err("unsupported certificate version".into());
                    }
                    header = true;
                }
                "V" => v = Some(rest.iter().map(|s| num(s)).collect::<Result<Vec<_>, _>>()?),
                "value" => {
                    let t = rest.get(0).ok_or("missing value")?;
                    let (a, b) = crate::parse_ratio(t)?;
                    p = Some(a);
                    q = Some(b);
                }
                "witness_v" => wv = Some(num(rest.get(0).ok_or("missing witness_v")?)?),
                "witness_s" => ws = Some(num(rest.get(0).ok_or("missing witness_s")?)?),
                "C" => c = Some(num(rest.get(0).ok_or("missing C")?)?),
                other => return Err(format!("unknown key '{}'", other)),
            }
        }
        if !header {
            return Err("missing header line".into());
        }
        Ok(Cert {
            v: v.ok_or("missing V")?,
            p: p.ok_or("missing value")?,
            q: q.ok_or("missing value")?,
            wv: wv.ok_or("missing witness_v")?,
            ws: ws.ok_or("missing witness_s")?,
            c: c.ok_or("missing C")?,
        })
    }

    /// Re-verify from scratch. Ok(()) means the Lean hypotheses of `isML_of_check` all hold,
    /// hence ML(V) = p/q. Err(reason) otherwise.
    pub fn check(&self) -> Result<(), String> {
        let v = &self.v;
        if v.is_empty() {
            return Err("V is empty".into());
        }
        if v.iter().any(|&x| x == 0) {
            return Err("V contains 0".into());
        }
        if v.iter().any(|&x| x > crate::MAX_SPEED) {
            return Err("speed above MAX_SPEED".into());
        }
        if self.p == 0 {
            return Err("p must be positive".into());
        }
        if 2 * (self.p as u128) > self.q as u128 {
            return Err("2p <= q fails".into());
        }
        if self.q > (1 << 40) {
            return Err("q too large for this checker".into());
        }
        // witness
        if !v.contains(&self.wv) {
            return Err("witness_v is not in V".into());
        }
        if self.ws >= self.wv {
            return Err("witness_s >= witness_v".into());
        }
        for &w in v {
            if !verify(self.p, self.q, self.wv, self.ws, w) {
                return Err(format!("witness fails against w = {}", w));
            }
        }
        // C bounds all sums
        let mut vs = v.clone();
        vs.sort_unstable();
        let mx = *vs.last().unwrap();
        if self.c < 2 * mx {
            return Err(format!("C = {} < 2 max V = {}", self.c, 2 * mx));
        }
        if self.c > 4 * mx + 64 {
            return Err("C is larger than 4 max V + 64: refused (the exhaustive check would be wasteful; use C = 2 max V)".into());
        }
        // hchk
        vs.dedup();
        for c in 1..=self.c {
            for b in 1..=c / 2 {
                // p c < q b
                if (self.p as u128) * (c as u128) < (self.q as u128) * (b as u128) {
                    for &x in &vs {
                        for s in 0..x {
                            if vs.iter().all(|&w| verify(b, c, x, s, w)) {
                                return Err(format!(
                                    "hchk fails: the threshold {}/{} > {}/{} passes at v = {}, s = {}",
                                    b, c, self.p, self.q, x, s
                                ));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// Text of a Lean snippet modelled on `LonelyNP.V1_isML` (NOT compiled by this release; no Lean was run).
pub fn emit_lean(cert: &Cert, name: &str) -> String {
    let set = cert.v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
    format!(
        "-- generated by `lonely emit-lean`; modelled on LonelyNP.V1_isML; not compiled by the generator\n\
         open LonelyNP in\n\
         theorem {name} : IsML ({{{set}}} : Finset ℕ) (({p} : ℝ) / {q}) := by\n\
         \x20 have := isML_of_check ({{{set}}} : Finset ℕ) (by decide) (by decide) {p} {q} (by norm_num) (by norm_num)\n\
         \x20   ⟨{wv}, by decide, {ws}, by decide, by decide⟩ {c} (by decide) (by decide +kernel)\n\
         \x20 simpa using this\n",
        name = name,
        set = set,
        p = cert.p,
        q = cert.q,
        wv = cert.wv,
        ws = cert.ws,
        c = cert.c
    )
}

pub fn describe(v: &[u64]) -> String {
    fmt_speeds(v)
}
