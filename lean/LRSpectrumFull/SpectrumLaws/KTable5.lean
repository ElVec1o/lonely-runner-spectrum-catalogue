import LRSpectrumFull.SpectrumLaws.KDefs

/-!
# SpectrumLaws.KTable5: kernel check of Lemma A (internal report F), part 5 of 6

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
/-- `Kc n = Kformula n` for `186 ≤ n ≤ 190`. -/
theorem ktab5a : chkK 186 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `191 ≤ n ≤ 195`. -/
theorem ktab5b : chkK 191 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `196 ≤ n ≤ 199`. -/
theorem ktab5c : chkK 196 4 = true := by decide +kernel

end SpectrumLaws
end LRSpectrumFull
