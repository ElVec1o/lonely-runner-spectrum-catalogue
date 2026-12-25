import LRSpectrumFull.SpectrumLaws.KDefs

/-!
# SpectrumLaws.KTable6: kernel check of Lemma A (internal report F), part 6 of 6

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
/-- `Kc n = Kformula n` for `200 ≤ n ≤ 204`. -/
theorem ktab6a : chkK 200 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `205 ≤ n ≤ 208`. -/
theorem ktab6b : chkK 205 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `Kc n = Kformula n` for `209 ≤ n ≤ 211`. -/
theorem ktab6c : chkK 209 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `K(211) = 5` (`211 - 1 = 210 = 2·3·5·7`, least prime not dividing it is `11`). -/
theorem Kc_211 : Kc 211 = 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `K(212) = 3` (from `r = 210`, `s = 3`, `β = 11`, `m = 4`): the first `n` where Lemma A's
closed form fails (`Kformula 212 = 1`). -/
theorem Kc_212 : Kc 212 = 3 := by decide +kernel

theorem Kformula_212 : Kformula 212 = 1 := by decide +kernel

end SpectrumLaws
end LRSpectrumFull
