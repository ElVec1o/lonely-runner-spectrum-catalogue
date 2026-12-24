#!/bin/bash
# Re-verify every row of every catalogue table with both algorithms, the witness time, the family
# formulas and the certificates. Usage: scripts/verify_all.sh   (from anywhere; builds the release binary before running)
# Exit code 0 only if every row of every table verifies.
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT" || exit 2
cargo build --release || exit 2
BIN="$ROOT/target/release/lonely"
rc=0
for f in T1_tight T2_second_value T3_theorem_v T4_K; do
  "$BIN" verify-table "data/$f.tsv" "$ROOT" || rc=1
done
# every certificate file listed under certs/ is re-checked from scratch
n=0; bad=0
for c in certs/*.cert; do
  n=$((n+1))
  "$BIN" check "$c" > /dev/null || { echo "REJECTED $c"; bad=$((bad+1)); }
done
echo "certificates: $n checked, $bad rejected"
[ "$bad" -eq 0 ] || rc=1
exit $rc
