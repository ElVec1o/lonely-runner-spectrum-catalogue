import LRSpectrumFull.Sext6.Gen5.Alive

/-!
# Gen5 lane B: the critical planes `bV ∪ {a}` (YGB Theorem 14.6 lower bound, generic level `1/N`)   (2026-12-10)

For integers `V_i` with `N ∤ V_i` and coprime `a, b ≥ 1` (`N ≥ 3`): some time puts `a` and every `b V_i` at distance
`≥ 1/N` from the integers, unless `b = 1` and `N ∣ a`. Time `t = (N k + 1)/(N b)`, `k` an inverse of `a` mod `b` shifted
so that `a t ≡ x/(N b)` with `x = b + ((a − b) mod N) ∈ [b, (N−1) b]`. (Same argument as `Stage1/Thm146.lean`, `N = 6`.)
-/

namespace Gen5.Flag

theorem dZ_window (N x b : ℤ) (hN : 2 ≤ N) (hb : 1 ≤ b) (h1 : b ≤ x) (h2 : x ≤ (N - 1) * b) :
    1 / (N : ℝ) ≤ dZ ((x : ℝ) / (N * b)) := by
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1r : (b : ℝ) ≤ x := by exact_mod_cast h1
  have h2r : (x : ℝ) ≤ (N - 1) * b := by exact_mod_cast h2
  have hpos : (0 : ℝ) < N * b := by positivity
  have hx0 : 0 ≤ (x : ℝ) / (N * b) := div_nonneg (by linarith) hpos.le
  have hx1 : (x : ℝ) / (N * b) < 1 := by rw [div_lt_one hpos]; nlinarith
  have hf : Int.fract ((x : ℝ) / (N * b)) = (x : ℝ) / (N * b) := Int.fract_eq_self.2 ⟨hx0, hx1⟩
  rw [dZ, hf]
  apply le_min
  · rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith
  · have : (x : ℝ) / (N * b) ≤ (N - 1) / N := by
      rw [div_le_div_iff₀ hpos (by positivity)]; nlinarith
    have e : (1 : ℝ) - (N - 1) / N = 1 / N := by field_simp; ring
    linarith

theorem plane_time (N a b : ℤ) (hN : 3 ≤ N) (hb : 1 ≤ b) (hc : IsCoprime a b) (hne : ¬ (b = 1 ∧ N ∣ a)) :
    ∃ k : ℤ, 1 / (N : ℝ) ≤ dZ ((a : ℝ) * ((N * k + 1 : ℤ) / (N * b))) := by
  obtain ⟨u, w, huw⟩ := hc
  set r := (a - b) % N
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < N := Int.emod_lt_of_pos _ (by omega)
  have hdiv := Int.ediv_add_emod (a - b) N
  set x := b + r
  have hx1 : b ≤ x := by simp only [x]; linarith
  have hx2 : x ≤ (N - 1) * b := by
    by_cases hb1 : b = 1
    · subst hb1
      have hr2 : r ≠ N - 1 := by
        intro h
        apply hne; refine ⟨rfl, (a - 1) / N + 1, ?_⟩
        rw [show (a - 1) % N = N - 1 from h] at hdiv; linarith
      simp only [x]; omega
    · have hb2 : 2 ≤ b := by omega
      simp only [x]; nlinarith
  obtain ⟨y, hy⟩ : ∃ y, x - a = N * y := ⟨-((a - b) / N), by simp only [x]; linarith⟩
  refine ⟨y * u, ?_⟩
  have key : a * (N * (y * u) + 1) = x + N * b * (-(y * w)) := by
    have : a * u = 1 - w * b := by linarith
    calc a * (N * (y * u) + 1) = N * y * (a * u) + a := by ring
      _ = N * y * (1 - w * b) + a := by rw [this]
      _ = x + N * b * (-(y * w)) := by linarith
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN1 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have e : (a : ℝ) * ((N * (y * u) + 1 : ℤ) / (N * b)) = (x : ℝ) / (N * b) + ((-(y * w) : ℤ) : ℝ) := by
    rw [mul_div_assoc', ← Int.cast_mul, key]
    push_cast
    field_simp
  rw [e, dZ_add_int]
  exact dZ_window N x b (by omega) hb hx1 hx2

/-- `‖V/N‖ ≥ 1/N` when `N ∤ V` -/
theorem dZ_frac (N V : ℤ) (hN : 2 ≤ N) (hV : ¬ N ∣ V) : 1 / (N : ℝ) ≤ dZ ((V : ℝ) / N) := by
  have hr0 : 0 ≤ V % N := Int.emod_nonneg _ (by omega)
  have hr1 : V % N < N := Int.emod_lt_of_pos _ (by omega)
  have hrz : V % N ≠ 0 := fun h => hV (Int.dvd_of_emod_eq_zero h)
  have hdiv := Int.ediv_add_emod V N
  have e : (V : ℝ) / N = ((V % N : ℤ) : ℝ) / (N * (1 : ℤ)) + ((V / N : ℤ) : ℝ) := by
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [show (V : ℝ) = ((N * (V / N) + V % N : ℤ) : ℝ) by rw [hdiv]]
    push_cast; field_simp; ring
  rw [e, dZ_add_int]
  exact dZ_window N _ 1 hN le_rfl (by omega) (by omega)

/-- **Critical plane, lower bound** (generic). -/
theorem plane_lonely {m : ℕ} (N a b : ℤ) (hN : 3 ≤ N) (hb : 1 ≤ b) (hc : IsCoprime a b)
    (hne : ¬ (b = 1 ∧ N ∣ a)) (V : Fin m → ℤ) (hV : ∀ i, ¬ N ∣ V i) :
    ∃ t : ℝ, 1 / (N : ℝ) ≤ dZ ((a : ℝ) * t) ∧ ∀ i, 1 / (N : ℝ) ≤ dZ (((b * V i : ℤ) : ℝ) * t) := by
  obtain ⟨k, hk⟩ := plane_time N a b hN hb hc hne
  refine ⟨_, hk, fun i => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN1 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have e : ((b * V i : ℤ) : ℝ) * ((N * k + 1 : ℤ) / (N * b)) = (V i : ℝ) / N + ((V i * k : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  rw [e, dZ_add_int]
  exact dZ_frac N (V i) (by omega) (hV i)

end Gen5.Flag

#print axioms Gen5.Flag.plane_lonely
