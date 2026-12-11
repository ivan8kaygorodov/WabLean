/-
  PART 6: Lemma lem:localinner-b, the homogeneous general case
  (`U(t^n) = u_n t^{n+j}`, `a ∉ ℤ` or `b ∉ {0,1,2}` or `j ≠ -a`): `u_n = κ(j+a+bn)`.
-/
import WabLean.P6Sep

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

/-- the `O`-part of `V(t^n + t^{n+r})` lies in the class `n - a` modulo `r` -/
lemma Ofl_class (a b : ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (n r M : ℤ)
    (hM : ipL (O (witt (single n 1 + single (n + r) 1))) M ≠ 0) :
    ∃ A0 : ℤ, a = A0 ∧ r ∣ M - (n - A0) ∧ (b = 0 ∨ b = 1 ∨ b = 2) := by
  obtain ⟨-, -, -, hOs⟩ := IsO_props a b O hO
  obtain ⟨A0, ha, hP, hb1⟩ := hOs _ M hM
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
    rcases hO with rfl | ⟨A1, -, h⟩
    · simp at hM
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  refine ⟨A0, ha, ?_, hb⟩
  simp only [Finsupp.add_apply, single_apply] at hP
  by_cases h1 : n = M + A0
  · rw [show M - (n - A0) = 0 by omega]; exact dvd_zero r
  · by_cases h2 : n + r = M + A0
    · exact ⟨1, by omega⟩
    · rw [if_neg h1, if_neg h2, add_zero] at hP; exact absurd rfl hP

/-- a two-point element of `V(t^n + t^{n+r})` outside the class of `O♭` lies in `im M(P)` -/
theorem twoV (a b : ℂ) (n r j : ℤ) (hr : 0 < r) (u u' : ℂ)
    (hcl : ∀ A0 : ℤ, a = A0 → (b = 0 ∨ b = 1 ∨ b = 2) → ¬ r ∣ j + A0)
    (hV : InV a b (single n 1 + single (n + r) 1) (single (n + j) u + single (n + r + j) u')) :
    ∃ k', br a b (eta k') (L n + L (n + r)) = u • I (n + j) + u' • I (n + r + j) := by
  obtain ⟨k, O, hO, hk⟩ := hV
  set P := single n (1:ℂ) + single (n + r) 1
  have ew : witt P = L n + L (n + r) := by simp [P, L]
  have hMBN : ∀ M, MB a b P k M = (((M - n : ℤ) : ℂ) + a + b * n) * k (M - n) +
      (((M - (n + r) : ℤ) : ℂ) + a + b * ((n + r : ℤ) : ℂ)) * k (M - (n + r)) := by
    intro M; rw [MB_apply, ew, map_add, Finsupp.add_apply, br_eta_L_true, br_eta_L_true]
  set k' : ℤ →₀ ℂ := k.filter (fun i => r ∣ i - j)
  refine ⟨k', ?_⟩
  ext ⟨t, M⟩
  rcases t with _ | _
  · simp [br_eta_L_false, I]
  · simp only [map_add, Finsupp.add_apply, br_eta_L_true, I, Finsupp.smul_apply, single_apply,
      smul_eq_mul, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero]
    by_cases hdiv : r ∣ M - n - j
    · have f1 : k' (M - n) = k (M - n) := by
        simp only [k', Finsupp.filter_apply]; rw [if_pos]; exact hdiv
      have f2 : k' (M - (n + r)) = k (M - (n + r)) := by
        simp only [k', Finsupp.filter_apply]; rw [if_pos]
        rw [show M - (n + r) - j = M - n - j - r by ring]; exact dvd_sub hdiv dvd_rfl
      rw [f1, f2, ← hMBN]
      have hYM := congrArg (fun w : ℤ →₀ ℂ => w M) hk
      simp only [Finsupp.add_apply, single_apply] at hYM
      have hO0 : ipL (O (witt P)) M = 0 := by
        by_contra hc
        obtain ⟨A0, ha, hdv, hb⟩ := Ofl_class a b O hO n r M hc
        apply hcl A0 ha hb
        have := dvd_sub hdv hdiv
        rw [show M - (n - A0) - (M - n - j) = j + A0 by ring] at this; exact this
      rw [hO0, add_zero] at hYM
      rw [← hYM]
    · have f1 : k' (M - n) = 0 := by
        simp only [k', Finsupp.filter_apply]; rw [if_neg]; exact hdiv
      have f2 : k' (M - (n + r)) = 0 := by
        simp only [k', Finsupp.filter_apply]; rw [if_neg]
        rw [show M - (n + r) - j = M - n - j - r by ring]
        intro h'; exact hdiv (by have := dvd_add h' (dvd_refl r); simpa using this)
      rw [f1, f2]; simp only [mul_zero, add_zero]
      rw [if_neg (by intro h'; apply hdiv; rw [show M - n - j = 0 by omega]; exact dvd_zero r),
        if_neg (by intro h'; apply hdiv; exact ⟨1, by omega⟩)]
      simp

/-- the homogeneous component `U_j(t^n) = U(t^n)_{n+j} t^{n+j}` -/
noncomputable def Uj (U : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (j : ℤ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun n => single (n + j) (U (single n 1) (n + j)))

lemma Uj_single (U : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (j n : ℤ) :
    Uj U j (single n 1) = single (n + j) (U (single n 1) (n + j)) := by
  simp [Uj, linearCombination_single]

/-- Lemma lem:localinner-b, step (2): the general homogeneous case. -/
theorem locB_general (a b : ℂ) (j : ℤ) (u : ℤ → ℂ)
    (hex : ∀ A0 : ℤ, a = A0 → (b = 0 ∨ b = 1 ∨ b = 2) → j + A0 ≠ 0)
    (hV : ∀ n r : ℤ, 0 < r → InV a b (single n 1 + single (n + r) 1)
      (single (n + j) (u n) + single (n + r + j) (u (n + r)))) :
    ∃ κ : ℂ, ∀ n, u n = κ * ((j:ℂ) + a + b * n) := by
  set C : ℤ → ℂ := fun n => (j:ℂ) + a + b * n
  obtain ⟨δ, hδ, hδb⟩ := exists_delta b
  -- the class condition holds for `r > |j + a|` (only relevant if `𝒪 ≠ 0`)
  have cls : ∀ r : ℤ, (‖(j:ℂ) + a‖ : ℝ) < r → ∀ A0 : ℤ, a = A0 → (b = 0 ∨ b = 1 ∨ b = 2) → ¬ r ∣ j + A0 := by
    intro r hr A0 ha hb hdv
    have hne := hex A0 ha hb
    subst ha
    obtain ⟨q, hq⟩ := hdv
    have hnorm : ((|j + A0| : ℤ) : ℝ) < r := by
      have : ‖(j:ℂ) + A0‖ = ((|j + A0| : ℤ) : ℝ) := by
        rw [show (j:ℂ) + A0 = ((j + A0 : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast]; push_cast; rfl
      linarith
    have hr0 : 0 < r := by have : (0:ℝ) < r := lt_of_le_of_lt (norm_nonneg _) hr; exact_mod_cast this
    have hq0 : q ≠ 0 := by intro h0; apply hne; rw [hq, h0, mul_zero]
    have : r ≤ |j + A0| := by rw [hq, abs_mul, abs_of_pos hr0]; have := Int.one_le_abs hq0; nlinarith
    have : ((r:ℤ):ℝ) ≤ ((|j + A0| : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  -- the two-point relations
  have tp : ∀ n r : ℤ, (‖(j:ℂ) + a‖ : ℝ) < r → ∃ k', br a b (eta k') (L n + L (n + r)) =
      u n • I (n + j) + u (n + r) • I (n + r + j) := by
    intro n r hr
    have hr0 : 0 < r := by have : (0:ℝ) < r := lt_of_le_of_lt (norm_nonneg _) hr; exact_mod_cast this
    exact twoV a b n r j hr0 (u n) (u (n + r)) (cls r hr) (hV n r hr0)
  set R0 : ℤ := (⌈‖(j:ℂ) + a‖⌉₊ : ℤ) + 1
  have hR0 : (‖(j:ℂ) + a‖ : ℝ) < R0 := by
    have := Nat.le_ceil ‖(j:ℂ) + a‖; simp only [R0]; push_cast; linarith
  have zero : ∀ n, C n = 0 → u n = 0 := by
    intro n hC
    obtain ⟨k', hk'⟩ := tp n R0 hR0
    have hR0p : 0 < R0 := by simp only [R0]; omega
    have := (lem_twopoint a b j n (n + R0) (by omega) (u n) (u (n + R0)) k' hk').1
    simp only at this
    apply this
    · simpa [C] using hC
    · intro l hl h0
      have hC' : (j:ℂ) + a + b * n = 0 := hC
      have : (l:ℂ) * ((n + R0 - n : ℤ) : ℂ) = 0 := by linear_combination h0 - hC'
      rw [show n + R0 - n = R0 by ring] at this
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd (by exact_mod_cast h1 : l = 0) (by omega)
      · exact absurd (by exact_mod_cast h1 : R0 = 0) (by omega)
  have rel : ∀ n, C n ≠ 0 → ∃ R : ℤ, ∀ r, R ≤ r → u n * C (n + r) = u (n + r) * C n := by
    intro n hC
    set δ' := min δ 1
    have hδ' : 0 < δ' := lt_min hδ one_pos
    set R : ℤ := (⌈(‖(j:ℂ) + a‖ + ‖C n‖) / δ'⌉₊ : ℤ) + 1
    refine ⟨R, fun r hr => ?_⟩
    have hRr : (‖(j:ℂ) + a‖ + ‖C n‖) / δ' < r := by
      have := Nat.le_ceil ((‖(j:ℂ) + a‖ + ‖C n‖) / δ')
      have : (R:ℝ) ≤ r := by exact_mod_cast hr
      simp only [R] at this; push_cast at this; linarith
    have hpos : (0:ℝ) ≤ (‖(j:ℂ) + a‖ + ‖C n‖) / δ' := by positivity
    have hr0 : 0 < r := by have : (0:ℝ) < r := lt_of_le_of_lt hpos hRr; exact_mod_cast this
    have hbig : ‖(j:ℂ) + a‖ + ‖C n‖ < δ' * r := by rwa [div_lt_iff₀ hδ', mul_comm] at hRr
    have h1 : ‖(j:ℂ) + a‖ < r := by
      have : δ' ≤ 1 := min_le_right _ _
      have : (0:ℝ) < r := by exact_mod_cast hr0
      nlinarith [norm_nonneg (C n)]
    obtain ⟨k', hk'⟩ := tp n r h1
    have := (lem_twopoint a b j n (n + r) (by omega) (u n) (u (n + r)) k' hk').2
    simp only at this
    have hCr : ‖C n‖ < (1:ℝ) * r := by
      have : δ' ≤ 1 := min_le_right _ _
      have : (0:ℝ) < r := by exact_mod_cast hr0
      nlinarith [norm_nonneg ((j:ℂ) + a)]
    have hCδ : ‖C n‖ < δ * r := by
      have : δ' ≤ δ := min_le_left _ _
      have : (0:ℝ) < r := by exact_mod_cast hr0
      nlinarith [norm_nonneg ((j:ℂ) + a)]
    have e := this (by
        intro l _ _; have := ne_of_large (C n) 0 r 1 (fun l hl => int_norm_ge_one l hl) hr0 hC hCr l
        simp only [C, zero_add] at this ⊢; rw [show n + r - n = r by ring]; exact this)
      (by
        intro l _; have := ne_of_large (C n) b r δ hδb hr0 hC hCδ l
        simp only [C] at this ⊢; push_cast; rw [show (n:ℂ) + r - n = r by ring]
        intro h'; apply this; linear_combination h')
    simp only [C]; push_cast at e ⊢
    rw [show (n:ℂ) + r - n = r by ring] at e
    linear_combination e
  by_cases hall : ∀ n, C n = 0
  · exact ⟨0, fun n => by rw [zero (n) (hall n)]; ring⟩
  push Not at hall
  obtain ⟨n0, hn0⟩ := hall
  refine ⟨u n0 / C n0, fun n => ?_⟩
  by_cases hCn : C n = 0
  · rw [zero n hCn]; simp only [C] at hCn; rw [hCn, mul_zero]
  obtain ⟨R1, hR1⟩ := rel n hCn
  obtain ⟨R2, hR2⟩ := rel n0 hn0
  set m1 := max (n + R1) (n0 + R2)
  obtain ⟨m, hm1, hm2, hCm⟩ : ∃ m, R1 ≤ m - n ∧ R2 ≤ m - n0 ∧ C m ≠ 0 := by
    by_cases h0 : C m1 = 0
    · refine ⟨m1 + 1, by omega, by omega, fun h1 => ?_⟩
      by_cases hb : b = 0
      · apply hCn; simp only [C, hb, zero_mul] at h1 ⊢; simpa using h1
      · apply hb; simp only [C] at h0 h1; push_cast at h1; linear_combination h1 - h0
    · exact ⟨m1, by omega, by omega, h0⟩
  have e1 := hR1 (m - n) hm1
  have e2 := hR2 (m - n0) hm2
  rw [show n + (m - n) = m by ring] at e1
  rw [show n0 + (m - n0) = m by ring] at e2
  have h3 : (u n * C n0 - u n0 * C n) * C m = 0 := by linear_combination (C n0) * e1 - (C n) * e2
  have h4 := (mul_eq_zero.1 h3).resolve_right hCm
  rw [div_mul_eq_mul_div, eq_div_iff hn0]; linear_combination h4

end Wab
