import LRSpectrumFull.SpectrumLaws.KDefs

/-!
# SpectrumLaws.KTable2: kernel check of Lemma A (internal report F), part 2 of 6

Each theorem is a closed Boolean
computation `chkK lo len = true` (`Kc n = Kformula n` for `lo ≤ n < lo + len`) closed by `decide +kernel`
(no `native_decide`), following the compiled pattern `PX/Inst.lean` (`chk9a` ... `chk9i`).
Ranges are sized so that each theorem costs about 1/18 of the whole table (cost grows like `n^2`).
Pre-validated by an independent C brute-force check (not included) (0 mismatches for `2 ≤ n ≤ 211`).

**Status.** UNCONDITIONAL (finite computation).  **Expected axioms.** none, or `propext` at most.
-/

namespace LRSpectrumFull
namespace SpectrumLaws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `118 ≤ n ≤ 128`. -/
theorem ktab2a : chkK 118 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `129 ≤ n ≤ 138`. -/
theorem ktab2b : chkK 129 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `139 ≤ n ≤ 147`. -/
theorem ktab2c : chkK 139 9 = true := by decide +kernel

end SpectrumLaws
end LRSpectrumFull
