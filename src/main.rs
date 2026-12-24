//! Command-line interface of the `lonely` crate. Run `lonely help`.

use lonely::{algo_a, algo_b, build, cert, fmt_ratio, fmt_speeds, gens, min_dist_at, parse_ratio, parse_speeds, scan, table};
use std::path::{Path, PathBuf};
use std::process::exit;

const HELP: &str = "lonely 0.1.0: exact maximum loneliness ML(V) = max_t min_{v in V} ||t v||

usage:
  lonely ml V...            ML of each set by Algorithm A and Algorithm B (must agree); V = comma separated speeds
  lonely ge V A/B           exact decision ML(V) >= A/B (Algorithm B); prints true or false
  lonely cert V             print a certificate (shape of the Lean lemma isML_of_check)
  lonely check FILE         re-verify a certificate from scratch (integer tests only); exit code 1 if rejected
  lonely emit-lean V [NAME] print a Lean snippet for the set (text only; not compiled by this program)
  lonely verify-table FILE [ROOT]   re-verify every row of a catalogue table (A, B, witness, formulas, certificates)
  lonely theorem-v N r m    the set {1..N}\\{r} u {m r} and the value max(1/(N+1), m/(m r + beta)) with A and B
  lonely kn N               the K(n) row for one n
  lonely scan n H [A/B]     all primitive n-subsets of [1,H] with ML <= A/B (default 2/(2n+1)), exact values
  lonely catalogue ROOT [--skip-t2|--only-t2]   regenerate data/*.tsv and certs/*.cert under ROOT (every row checked)
  lonely selftest           the control battery
exit codes: 0 success, 1 failure (disagreement, rejected certificate, failing row), 2 usage error";

fn die(msg: &str) -> ! {
    eprintln!("error: {}", msg);
    exit(2)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("help");
    match cmd {
        "help" | "-h" | "--help" => println!("{}", HELP),
        "ml" => {
            if args.len() < 3 {
                die("ml needs at least one set");
            }
            let mut bad = false;
            for s in &args[2..] {
                let v = parse_speeds(s).unwrap_or_else(|e| die(&e));
                match (algo_a::ml(&v), algo_b::ml(&v)) {
                    (Ok(a), Ok(b)) => {
                        let agree = a.value == b;
                        println!(
                            "{}\tML={}\twitness_t={}\tn_maximisers={}\tA={}\tB={}\t{}",
                            fmt_speeds(&v),
                            fmt_ratio(a.value),
                            fmt_ratio(a.witness),
                            a.n_maximisers,
                            fmt_ratio(a.value),
                            fmt_ratio(b),
                            if agree { "agree" } else { "DISAGREE" }
                        );
                        if !agree {
                            bad = true;
                        }
                        match min_dist_at(&v, a.witness) {
                            Ok(m) if m == a.value => {}
                            _ => {
                                println!("WITNESS CHECK FAILED");
                                bad = true;
                            }
                        }
                    }
                    (Err(e), _) | (_, Err(e)) => {
                        eprintln!("error: {}", e);
                        bad = true;
                    }
                }
            }
            exit(if bad { 1 } else { 0 });
        }
        "ge" => {
            if args.len() != 4 {
                die("usage: lonely ge V A/B");
            }
            let v = parse_speeds(&args[2]).unwrap_or_else(|e| die(&e));
            let (a, b) = parse_ratio(&args[3]).unwrap_or_else(|e| die(&e));
            match algo_b::ge(&v, a, b) {
                Ok(r) => println!("{}", r),
                Err(e) => die(&e),
            }
        }
        "cert" => {
            if args.len() != 3 {
                die("usage: lonely cert V");
            }
            let v = parse_speeds(&args[2]).unwrap_or_else(|e| die(&e));
            match cert::make(&v) {
                Ok(c) => print!("{}", c.to_text()),
                Err(e) => die(&e),
            }
        }
        "check" => {
            if args.len() != 3 {
                die("usage: lonely check FILE");
            }
            let txt = std::fs::read_to_string(&args[2]).unwrap_or_else(|e| die(&format!("{}: {}", args[2], e)));
            match cert::Cert::parse(&txt).and_then(|c| c.check().map(|_| c)) {
                Ok(c) => println!("ACCEPTED: ML({}) = {}/{}", fmt_speeds(&c.v), c.p, c.q),
                Err(e) => {
                    println!("REJECTED: {}", e);
                    exit(1)
                }
            }
        }
        "emit-lean" => {
            if args.len() < 3 {
                die("usage: lonely emit-lean V [NAME]");
            }
            let v = parse_speeds(&args[2]).unwrap_or_else(|e| die(&e));
            let name = args.get(3).cloned().unwrap_or_else(|| "V_isML".to_string());
            match cert::make(&v) {
                Ok(c) => print!("{}", cert::emit_lean(&c, &name)),
                Err(e) => die(&e),
            }
        }
        "verify-table" => {
            if args.len() < 3 {
                die("usage: lonely verify-table FILE [ROOT]");
            }
            let root = args.get(3).map(PathBuf::from).unwrap_or_else(|| PathBuf::from("."));
            match table::verify_file(Path::new(&args[2]), &root) {
                Ok(rep) => {
                    println!("{}: {} rows, {} verified, {} failed", args[2], rep.rows, rep.ok, rep.failures.len());
                    for f in &rep.failures {
                        println!("FAIL {}", f);
                    }
                    if !rep.failures.is_empty() {
                        exit(1)
                    }
                }
                Err(e) => die(&e),
            }
        }
        "theorem-v" => {
            if args.len() != 5 {
                die("usage: lonely theorem-v N r m");
            }
            let p = |s: &str| s.parse::<u64>().unwrap_or_else(|_| die("integers expected"));
            let (n, r, m) = (p(&args[2]), p(&args[3]), p(&args[4]));
            if !(2 <= n && n < 2 * r && r <= n && m >= 2) {
                die("Theorem V needs N >= 2, N < 2r, r <= N, m >= 2");
            }
            let v = gens::theorem_v_set(n, r, m);
            let f = gens::theorem_v_value(n, r, m);
            let a = algo_a::ml(&v).unwrap_or_else(|e| die(&e));
            let b = algo_b::ml(&v).unwrap_or_else(|e| die(&e));
            println!("{}\tformula={}\tA={}\tB={}\tbeta={}\ttight={}", fmt_speeds(&v), fmt_ratio(f), fmt_ratio(a.value), fmt_ratio(b), gens::beta(n, r), f == (1, n + 1));
            if a.value != f || b != f {
                exit(1)
            }
        }
        "kn" => {
            let n: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or_else(|| die("usage: lonely kn N"));
            let k = gens::k_of(n);
            println!("n={}\tK={}\targ(r,m,beta)={:?}", n, k.k, k.arg);
        }
        "scan" => {
            if args.len() < 4 || args.len() > 5 {
                die("usage: lonely scan n H [CAP]   (CAP = A/B, default 2/(2n+1))");
            }
            let n: usize = args[2].parse().unwrap_or_else(|_| die("n"));
            let h: u64 = args[3].parse().unwrap_or_else(|_| die("H"));
            let cap = match args.get(4) {
                Some(c) => parse_ratio(c).unwrap_or_else(|e| die(&e)),
                None => (2, 2 * n as u64 + 1),
            };
            let r = scan::scan(n, h, cap.0, cap.1);
            println!("# n={} H={} cap={}/{} primitive_sets={} hits(ML<=cap)={}", n, h, cap.0, cap.1, r.sets, r.hits.len());
            for (v, m) in &r.hits {
                println!("{}\t{}", fmt_speeds(v), fmt_ratio(*m));
            }
        }
        "catalogue" => {
            if args.len() < 3 {
                die("usage: lonely catalogue ROOT [--skip-t2]");
            }
            let root = PathBuf::from(&args[2]);
            let skip_t2 = args.iter().any(|a| a == "--skip-t2");
            let only_t2 = args.iter().any(|a| a == "--only-t2");
            std::fs::create_dir_all(root.join("data")).unwrap();
            std::fs::create_dir_all(root.join("certs")).unwrap();
            let mut dropped: Vec<String> = Vec::new();
            if !only_t2 {
                let t1 = build::build_t1(&root, &mut dropped).unwrap_or_else(|e| die(&e));
                println!("T1 rows: {}", t1);
                let t3 = build::build_t3(&root, &mut dropped).unwrap_or_else(|e| die(&e));
                println!("T3 rows: {}", t3);
                let t4 = build::build_t4(&root, &mut dropped).unwrap_or_else(|e| die(&e));
                println!("T4 rows: {}", t4);
            }
            if !skip_t2 {
                let t2 = build::build_t2(&root, &mut dropped, None).unwrap_or_else(|e| die(&e));
                println!("T2 rows: {}", t2.rows);
                print!("{}", t2.log);
            }
            println!("dropped rows: {}", dropped.len());
            for d in &dropped {
                println!("DROPPED {}", d);
            }
            if !dropped.is_empty() {
                exit(1)
            }
        }
        "selftest" => {
            let controls: Vec<(Vec<u64>, (u64, u64))> = vec![
                (vec![1, 2, 3, 4, 5], (1, 6)),
                (vec![1, 3, 4, 7], (1, 5)),
                (vec![7, 19], (1, 2)),
                (vec![3, 4, 7, 11], (2, 9)),
                (vec![1, 4, 6, 7, 10, 11, 12, 13, 16, 17, 19, 23], (1, 9)),
                (vec![1, 5, 6, 11, 16, 17], (5, 33)),
                (vec![1, 2, 3, 4, 5, 7, 12], (1, 8)),
                (vec![1, 2, 3, 4, 5, 7, 18], (3, 23)),
                (vec![5], (1, 2)),
            ];
            let mut ok = true;
            for (v, e) in &controls {
                let r = table::check_set(v, *e);
                println!("{}\t{}\t{}", fmt_speeds(v), fmt_ratio(*e), match &r { Ok(_) => "OK".to_string(), Err(m) => format!("FAIL {}", m) });
                ok &= r.is_ok();
            }
            println!("{}", if ok { "SELFTEST PASS" } else { "SELFTEST FAIL" });
            exit(if ok { 0 } else { 1 });
        }
        _ => {
            eprintln!("{}", HELP);
            exit(2)
        }
    }
}
