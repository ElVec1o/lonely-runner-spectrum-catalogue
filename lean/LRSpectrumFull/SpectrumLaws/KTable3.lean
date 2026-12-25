import LRSpectrumFull.SpectrumLaws.KDefs

/-!
# SpectrumLaws.KTable3: kernel check of Lemma A (internal report F), part 3 of 6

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
/-- `Kc n = Kformula n` for `148 ≤ n ≤ 155`. -/
theorem ktab3a : chkK 148 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `156 ≤ n ≤ 162`. -/
theorem ktab3b : chkK 156 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `163 ≤ n ≤ 168`. -/
theorem ktab3c : chkK 163 6 = true := by decide +kernel

end SpectrumLaws
end LRSpectrumFull
