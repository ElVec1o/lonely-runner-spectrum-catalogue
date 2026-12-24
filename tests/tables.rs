//! The shipped catalogue tables re-verify (T1, T2, T4 fully; T3 on a sample: the CLI re-verifies all T3 rows).
use lonely::table;
use std::path::Path;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn t1_t2_t4_verify() {
    for f in ["data/T1_tight.tsv", "data/T2_second_value.tsv", "data/T4_K.tsv"] {
        let rep = table::verify_file(&root().join(f), root()).unwrap();
        assert!(rep.rows > 0);
        assert!(rep.failures.is_empty(), "{}: {:?}", f, rep.failures);
        assert_eq!(rep.rows, rep.ok);
    }
}

#[test]
fn t1_row_counts_match_the_draft_sequence() {
    let t = table::Table::read(&root().join("data/T1_tight.tsv")).unwrap();
    let cn = t.col("n").unwrap();
    let counts: Vec<usize> = (1..=13).map(|n| t.rows.iter().filter(|r| r[cn] == n.to_string()).count()).collect();
    assert_eq!(counts, vec![1, 1, 1, 2, 2, 1, 3, 1, 1, 1, 1, 1, 2]);
}

#[test]
fn t3_sample_verifies() {
    let t = table::Table::read(&root().join("data/T3_theorem_v.tsv")).unwrap();
    // write every 37th row to a temporary table and verify it
    let mut s = t.header.join("\t") + "\n";
    for (i, r) in t.rows.iter().enumerate() {
        if i % 37 == 0 {
            s.push_str(&r.join("\t"));
            s.push('\n');
        }
    }
    let dir = std::env::temp_dir().join(format!("lonely_t3_sample_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join("sample.tsv");
    std::fs::write(&p, s).unwrap();
    let rep = table::verify_file(&p, root()).unwrap();
    std::fs::remove_dir_all(&dir).ok();
    assert!(rep.rows > 200);
    assert!(rep.failures.is_empty(), "{:?}", rep.failures);
}

#[test]
fn a_wrong_row_is_detected() {
    let dir = std::env::temp_dir().join(format!("lonely_bad_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join("bad.tsv");
    std::fs::write(&p, "id\tn\tspeeds\tml\nX1\t6\t1,5,6,11,16,17\t2/13\nX2\t7\t1,2,3,4,5,7,18\t3/23\nX3\t12\t1,4,6,7,10,11,12,13,16,17,19,23\t2/25\n").unwrap();
    let rep = table::verify_file(&p, root()).unwrap();
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(rep.rows, 3);
    assert_eq!(rep.ok, 1);
    assert_eq!(rep.failures.len(), 2);
}
