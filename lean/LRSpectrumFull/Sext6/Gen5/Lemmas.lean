import LRSpectrumFull.Sext6.Gen5.Check
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Gen5: short lemmas behind the checker (2026-12-10)

1. fast path = integer semantics (`toI`, `term`, `distP`);
2. time witness ⇒ every runner at distance ≥ 1/5 at `t = a/q`;
3. polygon lemma (linear part): an integer value between two vertex values is attained on the segment,
   and every point of the segment satisfies the alive constraints;
4. box covers ellipsoid: `c_i² · det Γ ≤ (cᵀ adj Γ c) · Γ_ii` for a positive definite Γ (Cauchy–Schwarz).
Nothing here is used by `Check.lean`.
-/

namespace Gen5

/-! ## 1. fast path -/

theorem toI_eq (a b : Nat) : toI (a, b) = (a : Int) - b := by
  simp [toI, Int.subNatNat_eq_coe]

theorem term_eq (ap an up un vp vn : Nat) :
    term ap an up un vp vn (fun tp tn => ((tp : Int) - tn)) =
      ((ap : Int) - an) * ((up : Int) - un) * ((vp : Int) - vn) := by
  simp only [term, force_eq, Nat.add_eq, Nat.mul_eq]
  push_cast; ring

theorem distP_eq (p n M : Nat) (hM : 0 < M) :
    (distP p n M : Int) = dist ((p : Int) - n) M := by
  simp only [distP, force_eq, dist]
  have hMi : (0 : Int) < M := by exact_mod_cast hM
  have key : (((p + n * (M - 1)) % M : Nat) : Int) = ((p : Int) - n) % M := by
    rw [Int.natCast_mod]
    have : ((p + n * (M - 1) : Nat) : Int) = ((p : Int) - n) + n * M := by
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM))]
      ring
    rw [this, Int.add_mul_emod_self_right]
  have hlt : (p + n * (M - 1)) % M < M := Nat.mod_lt _ hM
  show ((min ((p + n * (M - 1)) % M) (M - (p + n * (M - 1)) % M) : Nat) : Int) = _
  rw [Nat.cast_min, Nat.cast_sub hlt.le, key]

/-! ## 2. time witness -/

/-- `nearestIntDist x = min (fract x) (1 - fract x)`; at `x = m/q` this is `dist m q / q`. -/
theorem witness_dist (m q : Int) (hq : 0 < q) :
    min (Int.fract ((m : ℝ) / q)) (1 - Int.fract ((m : ℝ) / q)) = (dist m q : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : Int.fract ((m : ℝ) / q) = ((m % q : Int) : ℝ) / q := by
    rw [Int.fract_eq_iff]
    have h0 : 0 ≤ m % q := Int.emod_nonneg _ hq.ne'
    have h1 : m % q < q := Int.emod_lt_of_pos _ hq
    refine ⟨div_nonneg (by exact_mod_cast h0) hqr.le, (div_lt_one hqr).2 (by exact_mod_cast h1), m / q, ?_⟩
    have e := Int.ediv_add_emod m q
    field_simp
    have e' : ((m : Int) : ℝ) = (q : ℝ) * ((m / q : Int) : ℝ) + ((m % q : Int) : ℝ) := by
      exact_mod_cast e.symm
    rw [e']; ring
  rw [hf, dist]
  have e1 : (1 : ℝ) - ((m % q : Int) : ℝ) / q = ((q - m % q : Int) : ℝ) / q := by
    push_cast; field_simp
  rw [e1, min_div_div_right hqr.le]
  push_cast; rfl

theorem witness_ok (v a q : Int) (hq : 0 < q) (h : q ≤ 5 * dist (v * a) q) :
    (1 : ℝ) / 5 ≤ min (Int.fract ((v : ℝ) * ((a : ℝ) / q))) (1 - Int.fract ((v : ℝ) * ((a : ℝ) / q))) := by
  have e : (v : ℝ) * ((a : ℝ) / q) = ((v * a : Int) : ℝ) / q := by push_cast; ring
  rw [e, witness_dist _ _ hq]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hqr]
  have : (q : ℝ) ≤ 5 * (dist (v * a) q : ℝ) := by exact_mod_cast h
  linarith

/-! ## 3. polygon (linear part) -/

/-- If an integer `z·q` lies between the values of `c` at two points `P, P'`, some point of the segment
has value exactly `z·q`; affine constraints satisfied at both ends hold there too. -/
theorem polygon_segment (c1 c2 : ℝ) (P P' : ℝ × ℝ) (z : ℝ)
    (hlo : c1 * P.1 + c2 * P.2 ≤ z) (hhi : z ≤ c1 * P'.1 + c2 * P'.2) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      c1 * (P.1 + s * (P'.1 - P.1)) + c2 * (P.2 + s * (P'.2 - P.2)) = z := by
  set f0 := c1 * P.1 + c2 * P.2
  set f1 := c1 * P'.1 + c2 * P'.2
  rcases eq_or_lt_of_le (le_trans hlo hhi) with h | h
  · exact ⟨0, le_refl _, zero_le_one, by simp; linarith⟩
  · refine ⟨(z - f0) / (f1 - f0), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith), ?_⟩
    have hne : f1 - f0 ≠ 0 := by linarith
    field_simp
    ring_nf
    nlinarith [hne]

theorem constraint_segment (a1 a2 lo hi : ℝ) (P P' : ℝ × ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : lo ≤ a1 * P.1 + a2 * P.2 ∧ a1 * P.1 + a2 * P.2 ≤ hi)
    (h1 : lo ≤ a1 * P'.1 + a2 * P'.2 ∧ a1 * P'.1 + a2 * P'.2 ≤ hi) :
    lo ≤ a1 * (P.1 + s * (P'.1 - P.1)) + a2 * (P.2 + s * (P'.2 - P.2)) ∧
      a1 * (P.1 + s * (P'.1 - P.1)) + a2 * (P.2 + s * (P'.2 - P.2)) ≤ hi := by
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, mul_nonneg hs0 (sub_nonneg.2 hs1)]

/-! ## 4. box covers ellipsoid -/

/-- Cauchy–Schwarz in integer form for a Gram matrix `Γ = B Bᵀ` (rows `b_i` of an integer basis):
`c_i = ⟨g, b_i⟩` with `g = π(h)`, `|g|² = N/D`, so `c_i² ≤ |g|² |b_i|²`. Stated via the projection vector. -/
theorem box_cover {n : Nat} (g b : Fin n → ℝ) (ci : ℝ) (hci : ci = ∑ x, g x * b x) :
    ci ^ 2 ≤ (∑ x, g x ^ 2) * (∑ x, b x ^ 2) := by
  subst hci
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g b

end Gen5
