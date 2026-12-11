/-
  PART 6: Lemma lem:separation and Corollary cor:scalar for arbitrary `b`
  (with `P = t^n + t^{n+r} ∈ 𝒫`, `r = nM + 1`).
-/
import WabLean.P6Base

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false
set_option linter.unusedVariables false

namespace Wab
open Finsupp

lemma int_norm_ge_one (l : ℤ) (hl : ((0:ℂ) + l) ≠ 0) : (1:ℝ) ≤ ‖(0:ℂ) + l‖ := by
  rw [zero_add, Complex.norm_intCast]
  have : l ≠ 0 := by intro h; apply hl; simp [h]
  exact_mod_cast Int.one_le_abs this

/-- Lemma lem:separation (any `b`): for every finite `S ⊂ ℤ` there are `n > 0`, `M > 0` such that
`V(t^n + t^{n+r}) ∩ ℂ[t^{±1}]_S = 0`, `r = nM + 1`. -/
theorem separationB (a b : ℂ) (S : Finset ℤ) :
    ∃ n M : ℤ, 0 < n ∧ 0 < M ∧ ∀ Y, Y.support ⊆ S →
      InV a b (single n 1 + single (n + (n * M + 1)) 1) Y → Y = 0 := by
  obtain ⟨δ, hδ, hδb⟩ := exists_delta b
  set Bs : ℝ := ∑ N ∈ S, ‖(N:ℂ) + a‖
  set Ds : ℤ := ∑ N ∈ S, |N|
  set κ : ℝ := ‖b - 1‖
  have hBs : ∀ N ∈ S, ‖(N:ℂ) + a‖ ≤ Bs := fun N hN =>
    Finset.single_le_sum (f := fun N : ℤ => ‖(N:ℂ) + a‖) (fun _ _ => norm_nonneg _) hN
  have hDs : ∀ N ∈ S, |N| ≤ Ds := fun N hN =>
    Finset.single_le_sum (f := fun N : ℤ => |N|) (fun _ _ => abs_nonneg _) hN
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hDs0 : 0 ≤ Ds := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hκ0 : 0 ≤ κ := norm_nonneg _
  set n : ℤ := (⌈Bs + Bs / κ⌉₊ : ℤ) + 1
  have hn1 : Bs + Bs / κ < n := by
    have := Nat.le_ceil (Bs + Bs / κ); simp only [n]; push_cast; linarith
  have hBsk : 0 ≤ Bs / κ := div_nonneg hBs0 hκ0
  have hnpos : 0 < n := by simp only [n]; omega
  have hnB : Bs < n := by linarith
  have hκn : ∀ (hb : b ≠ 1), Bs < κ * n := by
    intro hb
    have hκ : 0 < κ := norm_pos_iff.2 (sub_ne_zero.2 hb)
    have : κ * (Bs + Bs / κ) = κ * Bs + Bs := by field_simp
    have h2 : κ * (Bs + Bs / κ) < κ * n := mul_lt_mul_of_pos_left hn1 hκ
    nlinarith
  set A1 : ℝ := Bs + κ * n
  set δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  set R0 : ℝ := A1 / δ' + Bs + n + 2 * Ds + 1
  set M : ℤ := (⌈R0⌉₊ : ℤ) + 1
  have hM0 : 0 < M := by simp only [M]; omega
  set r : ℤ := n * M + 1
  have hrM : M + 1 ≤ r := by simp only [r]; nlinarith
  have hR0r : R0 < r := by
    have := Nat.le_ceil R0
    have : (M:ℝ) + 1 ≤ r := by exact_mod_cast hrM
    simp only [M] at this; push_cast at this; linarith
  have hr : 0 < r := by omega
  have hA1 : 0 ≤ A1 := by positivity
  have hrA1 : A1 < δ' * r := by
    have : A1 / δ' < r := by
      have : (0:ℝ) ≤ Bs + n + 2 * Ds + 1 := by
        have : (0:ℝ) ≤ Ds := by exact_mod_cast hDs0
        have : (0:ℝ) < n := by exact_mod_cast hnpos
        linarith
      linarith
    rwa [div_lt_iff₀ hδ', mul_comm] at this
  refine ⟨n, M, hnpos, hM0, sepCore a b S n r hr ?_ ?_ ?_⟩
  · -- distinct elements of `S` lie in different classes
    intro N hN M' hM' hne hdiv
    obtain ⟨q, hq⟩ := hdiv
    have hq0 : q ≠ 0 := by intro h0; apply hne; rw [h0, mul_zero] at hq; omega
    have h1 := hDs M' hM'; have h2 := hDs N hN
    have : r ≤ |M' - N| := by rw [hq, abs_mul, abs_of_pos hr]; have := Int.one_le_abs hq0; nlinarith
    have : |M' - N| ≤ |M'| + |N| := abs_sub _ _
    have : (2 * Ds + 1 : ℝ) < r := by
      have : (0:ℝ) ≤ A1 / δ' := div_nonneg hA1 hδ'.le
      have : (0:ℝ) < n := by exact_mod_cast hnpos
      linarith
    have : 2 * Ds + 1 < r := by exact_mod_cast this
    omega
  · -- the class of `n - a` contains no element of `S`
    intro A0 ha N hN hdiv
    subst ha
    have hNA : ((|N + A0| : ℤ) : ℝ) ≤ Bs := by
      have := hBs N hN
      rw [show (N:ℂ) + A0 = ((N + A0 : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast] at this
      exact_mod_cast this
    have hNA' : ((|N + A0| : ℤ) : ℝ) < n := by linarith
    obtain ⟨q, hq⟩ := hdiv
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      have : |N + A0| = n := by rw [show N + A0 = n by omega, abs_of_pos hnpos]
      have : ((|N + A0| : ℤ) : ℝ) = n := by exact_mod_cast this
      linarith
    · have : r ≤ |N - (n - A0)| := by rw [hq, abs_mul, abs_of_pos hr]; have := Int.one_le_abs hq0; nlinarith
      have h3 : |N - (n - A0)| ≤ |N + A0| + |n| := by
        rw [show N - (n - A0) = (N + A0) - n by ring]; exact abs_sub _ _
      have : ((|N - (n - A0)| : ℤ) : ℝ) < r := by
        have : ((|N - (n - A0)| : ℤ) : ℝ) ≤ ((|N + A0| : ℤ) : ℝ) + n := by
          have := h3; rw [abs_of_pos hnpos] at this; exact_mod_cast this
        have : (0:ℝ) ≤ A1 / δ' := div_nonneg hA1 hδ'.le
        have : (0:ℝ) ≤ Ds := by exact_mod_cast hDs0
        linarith
      have : |N - (n - A0)| < r := by exact_mod_cast this
      omega
  · -- the coefficients `c_l`, `c'_l` do not vanish
    intro N hN hcond l
    set A : ℂ := (N:ℂ) + a + (b - 1) * n
    have hAle : ‖A‖ ≤ A1 := by
      calc ‖A‖ ≤ ‖(N:ℂ) + a‖ + ‖(b - 1) * (n:ℂ)‖ := norm_add_le _ _
        _ = ‖(N:ℂ) + a‖ + κ * n := by
            rw [norm_mul, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hnpos)]
        _ ≤ A1 := by have := hBs N hN; simp only [A1]; linarith
    have hA0 : A ≠ 0 := by
      by_cases hb : b = 1
      · have : (N:ℂ) + a ≠ 0 := hcond.resolve_left (not_not.2 hb)
        simp only [A, hb, sub_self, zero_mul, add_zero]; exact this
      · intro h0
        have h1 : ‖(b - 1) * (n:ℂ)‖ = κ * n := by
          rw [norm_mul, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hnpos)]
        have h2 : (b - 1) * (n:ℂ) = -((N:ℂ) + a) := by linear_combination h0
        rw [h2, norm_neg] at h1
        have := hBs N hN; have := hκn hb; linarith
    have hAr : ‖A‖ < (1:ℝ) * r := by
      have : δ' ≤ 1 := min_le_right _ _
      have : (0:ℝ) < r := by exact_mod_cast hr
      nlinarith
    have hAδ : ‖A‖ < δ * r := by
      have : δ' ≤ δ := min_le_left _ _
      have : (0:ℝ) < r := by exact_mod_cast hr
      nlinarith
    constructor
    · have := ne_of_large A 0 r 1 (fun l hl => int_norm_ge_one l hl) hr hA0 hAr l
      simpa using this
    · exact ne_of_large A b r δ hδb hr hA0 hAδ l

/-- Corollary cor:scalar (any `b`): if for every `Q` and every `P = t^n + t^{n+r}` (`r = nM+1`)
there is `ν` with `H(Q) - νQ ∈ V(P)`, then `H` is a scalar map. -/
theorem scalarB (a b : ℂ) (H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
    (h : ∀ Q : ℤ →₀ ℂ, ∀ n M : ℤ, 0 < n → 0 < M →
      ∃ ν : ℂ, InV a b (single n 1 + single (n + (n * M + 1)) 1) (H Q - ν • Q)) :
    ∃ ν0 : ℂ, ∀ Q, H Q = ν0 • Q := by
  have loc : ∀ Q, ∃ ν : ℂ, H Q = ν • Q := by
    intro Q
    obtain ⟨n, M, hn, hM, hsep⟩ := separationB a b ((H Q).support ∪ Q.support)
    obtain ⟨ν, hν⟩ := h Q n M hn hM
    refine ⟨ν, ?_⟩
    have := hsep (H Q - ν • Q) (by
      intro N hN; simp only [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply] at hN
      simp only [Finset.mem_union, Finsupp.mem_support_iff]
      by_contra hc; push Not at hc; apply hN; rw [hc.1, hc.2]; simp) hν
    exact sub_eq_zero.1 this
  obtain ⟨ν0, h0⟩ := loc (single 0 1)
  refine ⟨ν0, ?_⟩
  have hj : ∀ j, H (single j 1) = ν0 • single j 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; exact h0
    obtain ⟨νj, hνj⟩ := loc (single j 1)
    obtain ⟨μ, hμ⟩ := loc (single 0 1 + single j 1)
    rw [map_add, h0, hνj] at hμ
    have e0 := congrArg (fun w : ℤ →₀ ℂ => w 0) hμ
    have ej := congrArg (fun w : ℤ →₀ ℂ => w j) hμ
    simp [single_apply, hj0, Ne.symm hj0] at e0 ej
    rw [hνj, ej, ← e0]
  intro Q
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, smul_add]
  | single j x => rw [show single j x = x • single j 1 by simp, map_smul, hj, smul_comm]

end Wab
