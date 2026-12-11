/-
  PART 9, §3: Theorem thm:monomial — `b = -1`, `u = A + Bη` with a monomial `A = ct^m`.
  Existence statements need no hypotheses; uniqueness uses `AutDescr a` (Corollary cor:LieAut).
-/
import WabLean.P9NormalB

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

/-! ### Solving `D_a(Y) = C` and dividing by a monomial -/

/-- `C ∈ img D_a` as soon as `C_N = 0` whenever `N + a = 0`. -/
lemma DL_surj (a : ℂ) (C : ℤ →₀ ℂ) (hC : ∀ N : ℤ, (N:ℂ) + a = 0 → C N = 0) :
    ∃ Y, DL a Y = C := by
  refine ⟨C.sum (fun j x => single j (x / ((j:ℂ) + a))), ?_⟩
  rw [map_finsuppSum]
  conv_rhs => rw [← C.sum_single]
  apply Finsupp.sum_congr
  intro j hj
  rw [DL_single]
  have : (j:ℂ) + a ≠ 0 := fun h => (Finsupp.mem_support_iff.1 hj) (hC j h)
  congr 1; field_simp

lemma lmul_div (m : ℤ) (c : ℂ) (hc : c ≠ 0) (Y : ℤ →₀ ℂ) :
    lmul (single m c) (lmul (single (-m) c⁻¹) Y) = Y := by
  rw [← lmul_assoc, lmul_single_single, add_neg_cancel, mul_inv_cancel₀ hc, lmul_one_left]

/-- `W_{(ct^m,B)} ≅ W_{(ct^m,B-C)}` for every `C` vanishing at the roots of `N + a`. -/
lemma uact_mono_reduce (a : ℂ) (m : ℤ) (c : ℂ) (hc : c ≠ 0) (C : ℤ →₀ ℂ)
    (hC : ∀ N : ℤ, (N:ℂ) + a = 0 → C N = 0) (B : ℤ →₀ ℂ) : UAct a (single m c) B (single m c) (B - C) := by
  obtain ⟨Y, hY⟩ := DL_surj a C hC
  have := uact_k a (single m c) B (lmul (single (-m) c⁻¹) Y)
  rwa [lmul_div m c hc, hY] at this

/-- Theorem thm:monomial (A): for `a ∉ ℤ`, `W_{(ct^m,B)} ≅ W_{(ct^m,0)}`. -/
theorem monomial_A (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (m : ℤ) (c : ℂ) (hc : c ≠ 0) (B : ℤ →₀ ℂ) :
    IsoP a (-1) (Wu (single m c) B) (Wu (single m c) 0) := by
  have := uact_mono_reduce a m c hc B (fun N h => absurd h (ha N)) B
  rw [sub_self] at this
  exact iso_Wu_of a _ _ _ _ this

/-- Theorem thm:monomial (B), first part: for `a = -j₀ ∈ ℤ`, `W_{(ct^m,B)} ≅ W_{(ct^m,β_{-a}t^{-a})}`. -/
theorem monomial_B (a : ℂ) (j0 : ℤ) (hj0 : (j0:ℂ) + a = 0) (m : ℤ) (c : ℂ) (hc : c ≠ 0) (B : ℤ →₀ ℂ) :
    IsoP a (-1) (Wu (single m c) B) (Wu (single m c) (single j0 (B j0))) := by
  have hC : ∀ N : ℤ, (N:ℂ) + a = 0 → (B - single j0 (B j0)) N = 0 := by
    intro N hN
    have : N = j0 := by exact_mod_cast (show (N:ℂ) = j0 by linear_combination hN - hj0)
    subst this; simp
  have := uact_mono_reduce a m c hc _ hC B
  rw [sub_sub_cancel] at this
  exact iso_Wu_of a _ _ _ _ this

/-- the coefficient `β_{-a}` is multiplied by a non-zero number under the action. -/
lemma uact_coef_j0 (a : ℂ) (j0 : ℤ) (hj0 : (j0:ℂ) + a = 0) (A B A' B' : ℤ →₀ ℂ) (h : UAct a A B A' B') :
    ∃ x : ℂ, x ≠ 0 ∧ B' j0 = x * B j0 := by
  obtain ⟨k, ε, s, γ, μ, hε, hγ, hμ, hs, -, rfl⟩ := h
  rw [Finsupp.sub_apply, DL_apply, hj0, zero_mul, sub_zero, act_apply ε s hε]
  refine ⟨μ * γ ^ (ε * (j0 - s)), mul_ne_zero hμ (zpow_ne_zero _ hγ), ?_⟩
  congr 2
  rcases admP_cases a ε s hε hs with ⟨rfl, rfl⟩ | ⟨rfl, hs'⟩
  · ring
  · have : s = 2 * j0 := by exact_mod_cast (show (s:ℂ) = 2 * j0 by rw [hs']; linear_combination -2 * hj0)
    subst this; ring

/-- Theorem thm:monomial (B), second part: for every `A`, the condition `β_{-a} = 0` is an
isomorphism invariant of `W_{(A,B)}`. -/
theorem monomial_B_inv (a : ℂ) (AD : AutDescr a) (j0 : ℤ) (hj0 : (j0:ℂ) + a = 0) (A B A' B' : ℤ →₀ ℂ)
    (h : IsoP a (-1) (Wu A B) (Wu A' B')) : (B j0 = 0 ↔ B' j0 = 0) := by
  obtain ⟨x, hx, e⟩ := uact_coef_j0 a j0 hj0 A B A' B' ((iso_Wu_iff a AD A B A' B').1 h)
  rw [e]; exact ⟨fun h0 => by rw [h0, mul_zero], fun h0 => (mul_eq_zero.1 h0).resolve_left hx⟩

/-- the first component: `A' = εA(γt^ε)`, and `ε = -1` only if `2a ∈ ℤ`. -/
lemma uact_A (a : ℂ) (A B A' B' : ℤ →₀ ℂ) (h : UAct a A B A' B') :
    ∃ (ε : ℤ) (γ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ (ε = -1 → ∃ s : ℤ, (s:ℂ) = -2 * a) ∧
      A' = (ε:ℂ) • phiE ε γ A := by
  obtain ⟨k, ε, s, γ, μ, hε, hγ, hμ, hs, hA, -⟩ := h
  refine ⟨ε, γ, hε, hγ, fun he => ⟨s, ?_⟩, hA⟩
  subst he; push_cast at hs; linear_combination hs

lemma mono_A_rel (ε : ℤ) (γ : ℂ) (m m' : ℤ) (c c' : ℂ) (hc' : c' ≠ 0)
    (h : single m' c' = (ε:ℂ) • phiE ε γ (single m c)) : m' = ε * m ∧ c' = ε * γ ^ m * c := by
  rw [phiE_single, smul_single, smul_eq_mul, Finsupp.single_eq_single_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨h1, by rw [h2]; ring⟩
  · exact absurd h1 hc'

/-- Theorem thm:monomial (C): if `W_{(ct^m,B)} ≅ W_{(c't^{m'},B')}`, then `m' = εm`, `c' = εγ^mc`, and
`ε = -1` is possible only if `2a ∈ ℤ`. -/
theorem monomial_C (a : ℂ) (AD : AutDescr a) (m m' : ℤ) (c c' : ℂ) (hc' : c' ≠ 0) (B B' : ℤ →₀ ℂ)
    (h : IsoP a (-1) (Wu (single m c) B) (Wu (single m' c') B')) :
    ∃ (ε : ℤ) (γ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ m' = ε * m ∧ c' = ε * γ ^ m * c ∧
      (ε = -1 → ∃ s : ℤ, (s:ℂ) = -2 * a) := by
  obtain ⟨ε, γ, hε, hγ, h2, hA⟩ := uact_A a _ _ _ _ ((iso_Wu_iff a AD _ _ _ _).1 h)
  obtain ⟨e1, e2⟩ := mono_A_rel ε γ m m' c c' hc' hA
  exact ⟨ε, γ, hε, hγ, e1, e2, h2⟩

/-! ### Theorem thm:monomial (D): the table -/

/-- the second component in the table: `B = 0`, or `a = -j₀ ∈ ℤ` and `B = t^{-a}`. -/
def BForm (a : ℂ) (B : ℤ →₀ ℂ) : Prop := B = 0 ∨ ∃ j0 : ℤ, (j0:ℂ) + a = 0 ∧ B = single j0 1

/-- the table of Theorem thm:monomial (D):
`(t^m, B)` with `m ≠ 0` (and `m ≥ 1` if `2a ∈ ℤ`), or `(c, B)` with `c ∈ ℂ^*`; `B = 0`, or `B = t^{-a}`
if `a ∈ ℤ`. (The constants `c` are taken modulo `±1` if `2a ∈ ℤ`, see `monomial_D_unique`.) -/
def MonoNF (a : ℂ) (A B : ℤ →₀ ℂ) : Prop :=
  BForm a B ∧ ((∃ m : ℤ, m ≠ 0 ∧ ((∃ s : ℤ, (s:ℂ) = -2 * a) → 1 ≤ m) ∧ A = single m 1) ∨
    (∃ c : ℂ, c ≠ 0 ∧ A = single 0 c))

lemma exists_zpow_eq' (m : ℤ) (hm : m ≠ 0) (x : ℂ) (hx : x ≠ 0) : ∃ γ : ℂ, γ ≠ 0 ∧ γ ^ m = x := by
  rcases lt_or_gt_of_ne hm with h | h
  · obtain ⟨γ, hγ, e⟩ := exists_zpow_eq (-m) (by omega) x⁻¹ (inv_ne_zero hx)
    refine ⟨γ, hγ, ?_⟩; rw [zpow_neg] at e; exact inv_injective e
  · exact exists_zpow_eq m (by omega) x hx

lemma mono_normA (a : ℂ) (m : ℤ) (hm : m ≠ 0) (c : ℂ) (hc : c ≠ 0) (B : ℤ →₀ ℂ) (hB : BForm a B) :
    UAct a (single m c) B (single m 1) B := by
  obtain ⟨γ, hγ, e⟩ := exists_zpow_eq' m hm c⁻¹ (inv_ne_zero hc)
  have hA : single m (1:ℂ) = ((1:ℤ):ℂ) • phiE 1 γ (single m c) := by
    rw [phiE_single, smul_single, e, mul_inv_cancel₀ hc]; simp
  rcases hB with rfl | ⟨j0, hj0, rfl⟩
  · refine ⟨0, 1, 0, γ, 1, Or.inl rfl, hγ, one_ne_zero, by simp, hA, ?_⟩
    simp [lmul_zero_right, shiftL]
  · refine ⟨0, 1, 0, γ, γ ^ (-j0), Or.inl rfl, hγ, zpow_ne_zero _ hγ, by simp, hA, ?_⟩
    rw [lmul_zero_right, map_zero, sub_zero, phiE_single, smul_single, shiftL_single,
      show (1:ℤ) * j0 + 0 = j0 by ring, smul_eq_mul, one_mul, ← zpow_add₀ hγ, neg_add_cancel, zpow_zero]

lemma mono_flip (a : ℂ) (s : ℤ) (hs : (s:ℂ) = -2 * a) (m : ℤ) (c : ℂ) (B : ℤ →₀ ℂ) (hB : BForm a B) :
    UAct a (single m c) B (single (-m) (-c)) B := by
  refine ⟨0, -1, s, 1, 1, Or.inr rfl, one_ne_zero, one_ne_zero, by rw [hs]; push_cast; ring, ?_, ?_⟩
  · rw [phiE_single, smul_single]; simp
  · rw [lmul_zero_right, map_zero, sub_zero, one_smul]
    rcases hB with rfl | ⟨j0, hj0, rfl⟩
    · simp [shiftL]
    · have : s = 2 * j0 := by exact_mod_cast (show (s:ℂ) = 2 * j0 by rw [hs]; linear_combination -2 * hj0)
      rw [phiE_single, shiftL_single, this, show (-1:ℤ) * j0 + 2 * j0 = j0 by ring]; simp

/-- Theorem thm:monomial (D), existence: every `W_{(ct^m,B)}` is isomorphic to an algebra of the table. -/
theorem monomial_D_exists (a : ℂ) (m : ℤ) (c : ℂ) (hc : c ≠ 0) (B : ℤ →₀ ℂ) :
    ∃ A' B', MonoNF a A' B' ∧ IsoP a (-1) (Wu (single m c) B) (Wu A' B') := by
  have step1 : ∃ B₁, BForm a B₁ ∧ IsoP a (-1) (Wu (single m c) B) (Wu (single m c) B₁) := by
    by_cases hZ : ∃ j0 : ℤ, (j0:ℂ) + a = 0
    · obtain ⟨j0, hj0⟩ := hZ
      have h1 := monomial_B a j0 hj0 m c hc B
      by_cases hb : B j0 = 0
      · exact ⟨0, Or.inl rfl, by rw [hb, single_zero] at h1; exact h1⟩
      · refine ⟨single j0 1, Or.inr ⟨j0, hj0, rfl⟩, isoP_trans h1 (iso_Wu_of a _ _ _ _ ?_)⟩
        refine ⟨0, 1, 0, 1, (B j0)⁻¹, Or.inl rfl, one_ne_zero, inv_ne_zero hb, by simp,
          by rw [Int.cast_one, one_smul, phiE_one], ?_⟩
        rw [lmul_zero_right, map_zero, sub_zero, phiE_one, shiftL_zero, smul_single, smul_eq_mul,
          inv_mul_cancel₀ hb]
    · simp only [not_exists] at hZ
      exact ⟨0, Or.inl rfl, monomial_A a hZ m c hc B⟩
  obtain ⟨B₁, hB₁, h1⟩ := step1
  by_cases hm : m = 0
  · subst hm; exact ⟨single 0 c, B₁, ⟨hB₁, Or.inr ⟨c, hc, rfl⟩⟩, h1⟩
  have h2 := isoP_trans h1 (iso_Wu_of a _ _ _ _ (mono_normA a m hm c hc B₁ hB₁))
  by_cases hfl : (∃ s : ℤ, (s:ℂ) = -2 * a) ∧ m < 0
  · obtain ⟨⟨s, hs⟩, hneg⟩ := hfl
    have h3 := isoP_trans h2 (iso_Wu_of a _ _ _ _ (mono_flip a s hs m 1 B₁ hB₁))
    have h4 := isoP_trans h3 (iso_Wu_of a _ _ _ _
      (mono_normA a (-m) (by omega) (-1) (by norm_num) B₁ hB₁))
    exact ⟨single (-m) 1, B₁, ⟨hB₁, Or.inl ⟨-m, by omega, fun _ => by omega, rfl⟩⟩, h4⟩
  · refine ⟨single m 1, B₁, ⟨hB₁, Or.inl ⟨m, hm, fun hs => ?_, rfl⟩⟩, h2⟩
    by_contra hlt; exact hfl ⟨hs, by omega⟩

lemma bform_eq (a : ℂ) (B B' : ℤ →₀ ℂ) (hB : BForm a B) (hB' : BForm a B')
    (hinv : ∀ j0 : ℤ, (j0:ℂ) + a = 0 → (B j0 = 0 ↔ B' j0 = 0)) : B' = B := by
  rcases hB with rfl | ⟨j0, hj0, rfl⟩ <;> rcases hB' with rfl | ⟨j1, hj1, rfl⟩
  · rfl
  · have := (hinv j1 hj1).1 (by simp); simp at this
  · have := (hinv j0 hj0).2 (by simp); simp at this
  · have : j1 = j0 := by exact_mod_cast (show (j1:ℂ) = j0 by linear_combination hj1 - hj0)
    rw [this]

/-- Theorem thm:monomial (D), uniqueness: two algebras of the table are isomorphic iff they coincide,
up to `c ↦ -c` for constant `A = c` when `2a ∈ ℤ`. -/
theorem monomial_D_unique (a : ℂ) (AD : AutDescr a) (A B A' B' : ℤ →₀ ℂ) (h : MonoNF a A B)
    (h' : MonoNF a A' B') :
    IsoP a (-1) (Wu A B) (Wu A' B') ↔
      B' = B ∧ (A' = A ∨ ((∃ s : ℤ, (s:ℂ) = -2 * a) ∧ ∃ c, A = single 0 c ∧ A' = single 0 (-c))) := by
  obtain ⟨hB, hA⟩ := h
  obtain ⟨hB', hA'⟩ := h'
  constructor
  · intro hiso
    have hu := (iso_Wu_iff a AD _ _ _ _).1 hiso
    refine ⟨bform_eq a B B' hB hB' (fun j0 hj0 => monomial_B_inv a AD j0 hj0 A B A' B' hiso), ?_⟩
    obtain ⟨ε, γ, hε, hγ, h2, hAA⟩ := uact_A a _ _ _ _ hu
    rcases hA with ⟨m, hm, hm1, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases hA' with ⟨m', hm', hm1', rfl⟩ | ⟨c', hc', rfl⟩
    · obtain ⟨e1, -⟩ := mono_A_rel ε γ m m' 1 1 one_ne_zero hAA
      rcases hε with rfl | rfl
      · left; rw [e1, one_mul]
      · exfalso; have := hm1 (h2 rfl); have := hm1' (h2 rfl); omega
    · obtain ⟨e1, -⟩ := mono_A_rel ε γ m 0 1 c' hc' hAA
      exfalso; rcases hε with rfl | rfl <;> omega
    · obtain ⟨e1, -⟩ := mono_A_rel ε γ 0 m' c 1 one_ne_zero hAA
      exfalso; apply hm'; rw [e1, mul_zero]
    · obtain ⟨-, e2⟩ := mono_A_rel ε γ 0 0 c c' hc' hAA
      rw [zpow_zero, mul_one] at e2
      rcases hε with rfl | rfl
      · left; rw [e2]; simp
      · right; exact ⟨h2 rfl, c, rfl, by rw [e2]; simp⟩
  · rintro ⟨rfl, rfl | ⟨⟨s, hs⟩, c, rfl, rfl⟩⟩
    · exact isoP_refl _ _ _
    · have := mono_flip a s hs 0 c _ hB
      rw [neg_zero] at this
      exact iso_Wu_of a _ _ _ _ this

end Wab
