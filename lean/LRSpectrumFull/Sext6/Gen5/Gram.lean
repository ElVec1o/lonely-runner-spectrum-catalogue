import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Real.Basic
import LRSpectrumFull.Sext6.Gen5.Check

/-!
# Gen5: Gram identities behind the tree quantities (2026-12-10)

For a node lattice with basis rows `B` (`d × n`) and Gram matrix `G = B Bᵀ`:

* `proj_orth`, `proj_sq`: for `h ∈ ℝⁿ` with dual coordinates `c = B h`, the projection of `h` to the row space is
  `p = Bᵀ G⁻¹ c`, `h - p` is orthogonal to every row, and `|p|² = cᵀ G⁻¹ c`.
* `det_mul_quad_inv`: `det G · cᵀ G⁻¹ c = cᵀ adj(G) c`, so `|p|² = N / D` with the checker's `N = cᵀ adj c`, `D = det G`.
* `det_bordered`: the Gram determinant of `B` plus one extra row `e` is `det G · (|e|² - βᵀ G⁻¹ β)`, `β = B e`
  (Schur complement): `D⁻ / D = |e - e_par|²`, the identity behind `m_k = D / D⁻` in R+.
* `adj3_eq`: the checker's list `adj3` is Mathlib's `adjugate` for 3×3 matrices.
-/

namespace Gen5

open Matrix

variable {d n : Type*} [Fintype d] [Fintype n] [DecidableEq d] [DecidableEq n]

theorem proj_orth (B : Matrix d n ℝ) (hG : IsUnit (B * Bᵀ).det) (h : n → ℝ) :
    B *ᵥ (h - Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ h))) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec, sub_self]

theorem proj_sq (B : Matrix d n ℝ) (hG : IsUnit (B * Bᵀ).det) (h : n → ℝ) :
    (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ h))) ⬝ᵥ (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ h))) =
      (B *ᵥ h) ⬝ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ h)) := by
  set c := B *ᵥ h
  set l := (B * Bᵀ)⁻¹ *ᵥ c
  have e1 : (Bᵀ *ᵥ l) ⬝ᵥ (Bᵀ *ᵥ l) = l ⬝ᵥ ((B * Bᵀ) *ᵥ l) := by
    rw [dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, dotProduct_comm]
  have e2 : (B * Bᵀ) *ᵥ l = c := by
    simp only [l, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
  rw [e1, e2, dotProduct_comm]

theorem det_mul_quad_inv (G : Matrix d d ℝ) (hG : IsUnit G.det) (c : d → ℝ) :
    G.det * (c ⬝ᵥ (G⁻¹ *ᵥ c)) = c ⬝ᵥ (G.adjugate *ᵥ c) := by
  rw [inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hG.ne_zero, one_mul]

/-- bordered Gram determinant (Schur complement) -/
theorem det_bordered (G : Matrix d d ℝ) [Invertible G] (β : d → ℝ) (ee : ℝ) :
    (fromBlocks G (of fun i (_ : Unit) => β i) (of fun (_ : Unit) j => β j) (of fun _ _ => ee)).det =
      G.det * (ee - β ⬝ᵥ (G⁻¹ *ᵥ β)) := by
  rw [det_fromBlocks₁₁]
  congr 1
  simp only [Matrix.det_unique, sub_apply, of_apply, invOf_eq_nonsing_inv, mul_apply, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

/-- the checker's `adj3` is Mathlib's adjugate -/
theorem adj3_eq (a b c d' e f g h i : ℤ) :
    adj3 [a, b, c, d', e, f, g, h, i] =
      let M : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, c; d', e, f; g, h, i]
      [M.adjugate 0 0, M.adjugate 0 1, M.adjugate 0 2, M.adjugate 1 0, M.adjugate 1 1, M.adjugate 1 2,
       M.adjugate 2 0, M.adjugate 2 1, M.adjugate 2 2] := by
  simp [adj3, adjugate_fin_three]
  ring_nf; simp

theorem det3_eq (a b c d' e f g h i : ℤ) :
    det3 [a, b, c, d', e, f, g, h, i] = (!![a, b, c; d', e, f; g, h, i] : Matrix (Fin 3) (Fin 3) ℤ).det := by
  rw [det_fin_three]; simp [det3]; ring

end Gen5
