import LRSpectrumFull.Sext6.Gen5.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# R+ (the internal stage-3 note Section 2): the exact form of YGB condition (R)   (2026-12-10)

Geometric core (YGB Lemma 14.1(a) stopped one step early): if `g ⟂ p` and every vector `p + (μ - a) g`
(`a ∈ ℤ`) has squared length at least `|g|²`, then `|p|² ≥ (1 - ‖μ‖²) |g|²`, with `‖μ‖` the distance from `μ`
to the nearest integer. `rplus_geom` states it for vectors of any real inner product space.

Integer form (`rplus_int`): with `m_k = D / D⁻`, `m_{k+1} = N / D` and `μ ≡ A / D (mod 1)`, the inequality is
`D² ≤ N D⁻ + a²`, `a = dist(A, D)`, which is the checker's test `rplus` / the R+ clause of `keepI`.
Still open for the full bridge: identifying `N/D`, `D/D⁻`, `A/D` with the flag quantities (Gram/adjugate
algebra of the node lattice).
-/

namespace Gen5

open RealInnerProductSpace

/-- one-dimensional core -/
theorem rplus_core (m m' s : ℝ) (h : m ≤ m' + s ^ 2 * m) : (1 - s ^ 2) * m ≤ m' := by nlinarith

/-- **R+, geometric form.** -/
theorem rplus_geom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g p : E) (μ : ℝ)
    (horth : ⟪p, g⟫ = 0)
    (hflag : ∀ a : ℤ, ‖g‖ ^ 2 ≤ ‖p + (μ - a) • g‖ ^ 2) (a : ℤ) :
    (1 - (μ - a) ^ 2) * ‖g‖ ^ 2 ≤ ‖p‖ ^ 2 := by
  have h := hflag a
  have e : ‖p + (μ - a) • g‖ ^ 2 = ‖p‖ ^ 2 + (μ - a) ^ 2 * ‖g‖ ^ 2 := by
    rw [@norm_add_sq_real, inner_smul_right, horth, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [e] at h
  exact rplus_core _ _ _ h

/-- the nearest integer to `A / D` is at distance `dist A D / D` -/
theorem nearest_int (A D : ℤ) (hD : 0 < D) :
    ∃ a0 : ℤ, |(A : ℝ) / D - a0| = (dist A D : ℝ) / D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have e := Int.ediv_add_emod A D
  have r0 := Int.emod_nonneg A hD.ne'
  have r1 := Int.emod_lt_of_pos A hD
  have eA : (A : ℝ) / D = (A / D : ℤ) + ((A % D : ℤ) : ℝ) / D := by
    have : (A : ℝ) = (D : ℝ) * ((A / D : ℤ) : ℝ) + ((A % D : ℤ) : ℝ) := by exact_mod_cast e.symm
    rw [this]; field_simp
  unfold dist
  rcases le_total (A % D) (D - A % D) with hm | hm
  · refine ⟨A / D, ?_⟩
    rw [min_eq_left hm, eA, add_sub_cancel_left, abs_of_nonneg (div_nonneg (by exact_mod_cast r0) hDr.le)]
  · refine ⟨A / D + 1, ?_⟩
    rw [min_eq_right hm, eA]
    have : ((A / D : ℤ) : ℝ) + ((A % D : ℤ) : ℝ) / D - ((A / D + 1 : ℤ) : ℝ) =
        -((((D - A % D) : ℤ) : ℝ) / D) := by
      push_cast; field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ D - A % D)) hDr.le)]

/-- **R+, integer form.** With `m_k = D/D⁻`, `m_{k+1} = N/D` and the R+ inequality at the nearest integer,
the checker's integer test holds. -/
theorem rplus_int (D Dm N A : ℤ) (hD : 0 < D) (hDm : 0 < Dm)
    (h : ∀ a0 : ℤ, (1 - ((A : ℝ) / D - a0) ^ 2) * ((D : ℝ) / Dm) ≤ (N : ℝ) / D) :
    D * D ≤ N * Dm + dist A D * dist A D := by
  obtain ⟨a0, ha⟩ := nearest_int A D hD
  have h1 := h a0
  have hsq : ((A : ℝ) / D - a0) ^ 2 = ((dist A D : ℝ) / D) ^ 2 := by rw [← sq_abs, ha]
  rw [hsq] at h1
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDmr : (0 : ℝ) < Dm := by exact_mod_cast hDm
  have key : ((D : ℝ) * D) ≤ (N : ℝ) * Dm + (dist A D : ℝ) * dist A D := by
    have e : (1 - ((dist A D : ℝ) / D) ^ 2) * ((D : ℝ) / Dm) =
        ((D : ℝ) * D - (dist A D : ℝ) * dist A D) / (D * Dm) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hDr] at h1
    nlinarith
  exact_mod_cast key

end Gen5
