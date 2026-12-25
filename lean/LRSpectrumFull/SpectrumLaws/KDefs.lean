/-!
# SpectrumLaws.KDefs: the one-entry excess function `K(n)`, computable definitions

This module imports nothing
(core Lean only), so the table modules `KTable1..6` that import it stay light.

**Definitions** (internal report F §2.1, conjecture C1):
* `betaSearch r b fuel`: the first `c ∈ [b, b + fuel)` with `gcd(c, r) = 1` (else `b + fuel`).
* `betaC N r = betaSearch r (N+1-r) (r+2)`: the least integer `≥ s = N+1-r` coprime to `r`
  (Theorem V's `β`; `KLaw.betaC_eq_betaFam` identifies it with `Sext6.Gap.betaFam`).
* `famExc n r m = (β - m(s-1)) / gcd(m, β)`: the Fan-Sun excess of the Theorem V value
  `m/(mr+β)` of `[n] \ {r} ∪ {mr}` (`KLaw.family_excess` proves it is `q - n b` in lowest terms).
* `famTerm n r m`: `famExc n r m` when `m ≥ 2` and `m(s-1) < β < ms` (the value is `< 1/n` and not
  tight), else `0`.
* `Kr n r`: maximum of `famTerm n r m` over `m ≤ β/(s-1)` (all admissible `m` lie there), for
  `n/2 < r < n`; else `0`.
* `Kc n = max 1 (max_r Kr n r)`: internal report F's `K(n)` (the `r = n` members, `s = 1`, have excess `1`).
* `Kformula n = (p - 1)/2` if `n ≡ 1 (mod 6)`, else `1`, with `p = betaC n (n-1)` (the least prime not
  dividing `n - 1`, `KLaw`).

**Lemmas (UNCONDITIONAL):** `le_foldr_max`, `betaSearch_succ`, `betaSearch_spec`, `betaC_spec`,
`famExc_le_Kc` (every admissible family excess is `≤ Kc n`), `one_le_Kc`.

**Pre-validation.** an independent C brute-force check (not included) mirrors these definitions with
the same truncated natural arithmetic and loop ranges and checks them against a brute force of internal report F's
definition (all `m ≤ 4n`): `Kc = Kbrute` for `2 ≤ n ≤ 213`, `Kc = Kformula` for `2 ≤ n ≤ 211`,
`Kc 211 = 5`, `Kc 212 = 3 ≠ 1 = Kformula 212` (2026-12-25).

**Expected axioms.** `propext` (from `omega`/`if` rewriting) at most; possibly none.
-/

namespace LRSpectrumFull
namespace SpectrumLaws

/-- The first `c ∈ [b, b + fuel)` with `gcd(c, r) = 1`; returns `b + fuel` if there is none. -/
def betaSearch (r : Nat) : Nat → Nat → Nat
  | b, 0 => b
  | b, fuel + 1 => if Nat.gcd b r = 1 then b else betaSearch r (b + 1) fuel

/-- Theorem V's `β(N, r)`: the least integer `≥ N + 1 - r` coprime to `r` (computable form). -/
def betaC (N r : Nat) : Nat := betaSearch r (N + 1 - r) (r + 2)

/-- The excess `(β - m(s-1))/gcd(m, β)` of the Theorem V value `m/(mr+β)`, `s - 1 = n - r`. -/
def famExc (n r m : Nat) : Nat := (betaC n r - m * (n - r)) / Nat.gcd m (betaC n r)

/-- `famExc` on admissible `m` (`m ≥ 2`, `m(s-1) < β < ms`), else `0`. -/
def famTerm (n r m : Nat) : Nat :=
  if 2 ≤ m ∧ m * (n - r) < betaC n r ∧ betaC n r < m * (n + 1 - r) then famExc n r m else 0

/-- Maximum of `famTerm n r m` over `m ≤ β/(s-1)`, for `n/2 < r < n`. -/
def Kr (n r : Nat) : Nat :=
  if n < 2 * r ∧ r < n then
    (List.range (betaC n r / (n - r) + 1)).foldr (fun m acc => max (famTerm n r m) acc) 0
  else 0

/-- **internal report F's `K(n)`**: the largest excess of a one-entry dilation `[n] \ {r} ∪ {mr}` below `1/n`
(at least `1`, attained by `r = n`). -/
def Kc (n : Nat) : Nat := max 1 ((List.range (n + 1)).foldr (fun r acc => max (Kr n r) acc) 0)

/-- Lemma A's closed form (valid for `2 ≤ n ≤ 211`): `(p-1)/2` if `n ≡ 1 (mod 6)`, else `1`,
with `p = betaC n (n-1)`. -/
def Kformula (n : Nat) : Nat := if n % 6 = 1 then (betaC n (n - 1) - 1) / 2 else 1

/-! ### Lemmas -/

theorem le_foldr_max {α : Type} (f : α → Nat) (x : α) :
    ∀ l : List α, x ∈ l → f x ≤ l.foldr (fun a acc => max (f a) acc) 0 := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a t ih =>
    intro h
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with h' | h'
    · rw [h']; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

theorem betaSearch_zero (r b : Nat) : betaSearch r b 0 = b := by
  first
  | rfl
  | simp [betaSearch]

theorem betaSearch_succ (r b f : Nat) :
    betaSearch r b (f + 1) = if Nat.gcd b r = 1 then b else betaSearch r (b + 1) f := by
  first
  | rfl
  | simp [betaSearch]

/-- `betaSearch` returns the least `c ≥ b` with `gcd(c, r) = 1`, provided one exists below `b + fuel`. -/
theorem betaSearch_spec (r : Nat) : ∀ fuel b : Nat,
    (∃ c, b ≤ c ∧ c < b + fuel ∧ Nat.gcd c r = 1) →
      b ≤ betaSearch r b fuel ∧ Nat.gcd (betaSearch r b fuel) r = 1 ∧
        ∀ c, b ≤ c → Nat.gcd c r = 1 → betaSearch r b fuel ≤ c := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hex
    obtain ⟨c, hc1, hc2, _⟩ := hex
    exfalso
    omega
  | succ f ih =>
    intro b hex
    rw [betaSearch_succ]
    by_cases hg : Nat.gcd b r = 1
    · rw [if_pos hg]
      exact ⟨Nat.le_refl b, hg, fun c hc _ => hc⟩
    · rw [if_neg hg]
      obtain ⟨c, hc1, hc2, hc3⟩ := hex
      have hcb : c ≠ b := by
        intro e
        rw [e] at hc3
        exact hg hc3
      obtain ⟨h1, h2, h3⟩ := ih (b + 1) ⟨c, by omega, by omega, hc3⟩
      refine ⟨by omega, h2, fun c' hc' hg' => h3 c' ?_ hg'⟩
      have hc'b : c' ≠ b := by
        intro e
        rw [e] at hg'
        exact hg hg'
      omega

/-- `betaC N r` satisfies Theorem V's specification of `β` (for `N < 2r`, `r ≤ N`). -/
theorem betaC_spec {N r : Nat} (hr1 : N < 2 * r) (hr2 : r ≤ N) :
    N + 1 ≤ r + betaC N r ∧ Nat.gcd (betaC N r) r = 1 ∧
      ∀ b, N + 1 ≤ r + b → Nat.gcd b r = 1 → betaC N r ≤ b := by
  have hex : ∃ c, N + 1 - r ≤ c ∧ c < N + 1 - r + (r + 2) ∧ Nat.gcd c r = 1 := by
    refine ⟨r + 1, by omega, by omega, ?_⟩
    rw [Nat.gcd_self_add_left, Nat.gcd_one_left]
  obtain ⟨h1, h2, h3⟩ := betaSearch_spec r (r + 2) (N + 1 - r) hex
  refine ⟨?_, h2, fun b hb hcop => h3 b (by omega) hcop⟩
  show N + 1 ≤ r + betaSearch r (N + 1 - r) (r + 2)
  omega

theorem one_le_Kc (n : Nat) : 1 ≤ Kc n := Nat.le_max_left _ _

/-- Boolean check `Kc n = Kformula n` for `lo ≤ n < lo + len` (closed by `decide +kernel` in the
`KTable*` modules; pattern of the compiled `PX/Inst.lean` `chk9`/`of_chk9`). -/
def chkK (lo len : Nat) : Bool := (List.range' lo len).all (fun n => decide (Kc n = Kformula n))

theorem of_chkK {lo len n : Nat} (h : chkK lo len = true) (h1 : lo ≤ n) (h2 : n < lo + len) :
    Kc n = Kformula n := by
  have := List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨h1, h2⟩)
  exact of_decide_eq_true this

/-- **Every admissible family excess is at most `Kc n`.** -/
theorem famExc_le_Kc {n r m : Nat} (hr1 : n < 2 * r) (hr2 : r < n) (hm : 2 ≤ m)
    (hlo : m * (n - r) < betaC n r) (hhi : betaC n r < m * (n + 1 - r)) :
    famExc n r m ≤ Kc n := by
  have hpos : 0 < n - r := by omega
  have hmem_m : m ∈ List.range (betaC n r / (n - r) + 1) := by
    rw [List.mem_range]
    have hle : m ≤ betaC n r / (n - r) := (Nat.le_div_iff_mul_le hpos).2 (Nat.le_of_lt hlo)
    omega
  have hmem_r : r ∈ List.range (n + 1) := by
    rw [List.mem_range]
    omega
  have h1 : famTerm n r m = famExc n r m := by
    unfold famTerm
    rw [if_pos ⟨hm, hlo, hhi⟩]
  have h2 : Kr n r =
      (List.range (betaC n r / (n - r) + 1)).foldr (fun m acc => max (famTerm n r m) acc) 0 := by
    unfold Kr
    rw [if_pos ⟨hr1, hr2⟩]
  have s1 : famTerm n r m ≤ Kr n r := by
    rw [h2]
    exact le_foldr_max (famTerm n r) m _ hmem_m
  have s2 : Kr n r ≤ (List.range (n + 1)).foldr (fun r acc => max (Kr n r) acc) 0 :=
    le_foldr_max (Kr n) r _ hmem_r
  have s3 : (List.range (n + 1)).foldr (fun r acc => max (Kr n r) acc) 0 ≤ Kc n :=
    Nat.le_max_right _ _
  rw [← h1]
  exact Nat.le_trans s1 (Nat.le_trans s2 s3)

end SpectrumLaws
end LRSpectrumFull
