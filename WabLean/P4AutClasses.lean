/-
  PART 4, §5: Theorem thm:aut-classes (b = -1), Lemma lem:HA, Remark rem:standard.
  * Corollary cor:TPAut (A), b = -1, in Laurent form:
    `A = εA(γt^ε)` and `B = μ t^s B(γt^ε) - D_a(kA)`.
  * (A) `Aut W_0 = Aut W`; (B) `A = 0` with the stabilizers (i) and (ii);
    (C) monomial `A = ct^m`; (D) `wid A ≥ 1`, `B ∈ ℂ[t^{±1}]_J`, with the count `g'` of the
    orientation-preserving part.
-/
import WabLean.P4Aut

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

/-! ### `φ_{ε,γ}`, shifts and `σ` on the ideal -/

lemma phiE_apply_mul (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (γ : ℂ) (Y : ℤ →₀ ℂ) (j : ℤ) :
    phiE ε γ Y (ε * j) = γ ^ j * Y j := by
  induction Y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single n x =>
    rw [phiE_single, single_apply, single_apply]
    by_cases h : n = j
    · subst h; simp; ring
    · rw [if_neg (by rcases hε with rfl | rfl <;> omega), if_neg h]; ring

lemma shiftL_zero (P : ℤ →₀ ℂ) : shiftL 0 P = P := by ext N; simp [shiftL_apply]

lemma shiftL_single (m j : ℤ) (x : ℂ) : shiftL m (single j x) = single (j + m) x := by
  ext N; rw [shiftL_apply]; simp only [single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma sig_eta (ε s : ℤ) (γ μ : ℂ) (B : ℤ →₀ ℂ) :
    sig ε s γ μ (eta B) = eta (shiftL s (μ • phiE ε γ B)) := by
  induction B using Finsupp.induction_linear with
  | zero => simp [shiftL]
  | add f g hf hg => simp only [map_add, hf, hg, smul_add, shiftL, Finsupp.mapDomain_add]
  | single n c =>
    rw [phiE_single, smul_single, shiftL_single]; simp [sigB]; ring_nf

/-! ### Corollary cor:TPAut (A), `b = -1`, Laurent form -/

/-- Corollary cor:TPAut (A), `b = -1`: `exp(ad kη)σ_{ε,s,γ,μ}` is an automorphism of
`W_{(A,B)}(a,-1)` iff `εφ_{ε,γ}(A) = A` (i.e. `A = εA(γt^ε)`) and
`t^s μ φ_{ε,γ}(B) - D_a(kA) = B` (i.e. `B = μt^sB(γt^ε) - D_a(kA)`). -/
theorem TPAut_minus1_L (a : ℂ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (A B : ℤ →₀ ℂ) :
    (∀ x y, Ek a k (sig ε s γ μ (dotU (witt A + eta B) x y)) =
        dotU (witt A + eta B) (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y))) ↔
      ((ε:ℂ) • phiE ε γ A = A ∧
        shiftL s (μ • phiE ε γ B) - DL a (lmul ((ε:ℂ) • phiE ε γ A) k) = B) := by
  rw [TPAut_A_minus1 a k ε s γ μ hε hγ]
  have e : sig ε s γ μ (witt A + eta B) - Da a (st (eta k) (sig ε s γ μ (witt A + eta B))) =
      witt ((ε:ℂ) • phiE ε γ A) + eta (shiftL s (μ • phiE ε γ B) - DL a (lmul ((ε:ℂ) • phiE ε γ A) k)) := by
    rw [map_add, sig_witt, sig_eta, map_add, st_Iw, st_eta_eta, add_zero, Da_eta', map_sub]
    abel
  rw [e]
  constructor
  · intro h; exact witt_eta_inj h
  · rintro ⟨h1, h2⟩; rw [h2, h1]

/-! ### Theorem thm:aut-classes (A), (B) -/

/-- Theorem thm:aut-classes (A): `Aut W_0(a,-1) = Aut W(a,-1)`. -/
theorem aut_classes_A (a : ℂ) (f : W →ₗ[ℂ] W) : IsAutU a 0 f ↔ IsAutW a f := by
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, fun x y => by simp⟩

/-- Theorem thm:aut-classes (B): for `u = Bη`, `exp(ad kη)σ_{ε,s,γ,μ} ∈ Aut W_u(a,-1)` iff
`μt^sB(γt^ε) = B`, with `k` arbitrary. -/
theorem aut_classes_B (a : ℂ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (B : ℤ →₀ ℂ) :
    (∀ x y, Ek a k (sig ε s γ μ (dotU (eta B) x y)) =
        dotU (eta B) (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y))) ↔
      shiftL s (μ • phiE ε γ B) = B := by
  have := TPAut_minus1_L a k ε s γ μ hε hγ 0 B
  simp only [map_zero, zero_add, smul_zero, lmul_zero_left, sub_zero, true_and] at this
  exact this

/-- the stabilizer condition coefficientwise: `μγ^jβ_j = β_{εj+s}` for all `j`. -/
theorem stab_coef (ε s : ℤ) (hε : ε = 1 ∨ ε = -1) (γ μ : ℂ) (B : ℤ →₀ ℂ) :
    shiftL s (μ • phiE ε γ B) = B ↔ ∀ j, μ * γ ^ j * B j = B (ε * j + s) := by
  have key : ∀ j, shiftL s (μ • phiE ε γ B) (ε * j + s) = μ * γ ^ j * B j := by
    intro j; rw [shiftL_apply, add_sub_cancel_right, Finsupp.smul_apply, smul_eq_mul,
      phiE_apply_mul ε hε]; ring
  constructor
  · intro h j; rw [← key, h]
  · intro h; ext N
    have hN : N = ε * (ε * (N - s)) + s := by rcases hε with rfl | rfl <;> ring
    rw [hN, key, h]

/-- Theorem thm:aut-classes (B)(i): `Stab(t^j)` consists of `(1,0,γ,γ^{-j})` and, if `j = -a`,
of `(-1,-2a,γ,γ^a)`. -/
theorem aut_classes_Bi (a : ℂ) (ε s : ℤ) (hε : ε = 1 ∨ ε = -1) (hs : (s:ℂ) + a = ε * a)
    (γ μ : ℂ) (hγ : γ ≠ 0) (hμ : μ ≠ 0) (j : ℤ) :
    shiftL s (μ • phiE ε γ (single j 1)) = single j 1 ↔
      (ε = 1 ∧ s = 0 ∧ μ * γ ^ j = 1) ∨ (ε = -1 ∧ (j:ℂ) = -a ∧ s = 2 * j ∧ μ * γ ^ j = 1) := by
  rw [stab_coef ε s hε]
  have core : (∀ i, μ * γ ^ i * (single j (1:ℂ)) i = (single j (1:ℂ)) (ε * i + s)) ↔
      (ε * j + s = j ∧ μ * γ ^ j = 1) := by
    constructor
    · intro h
      have hj := h j
      simp only [single_eq_same, mul_one] at hj
      by_cases hjj : ε * j + s = j
      · rw [hjj, single_eq_same] at hj; exact ⟨hjj, hj⟩
      · rw [single_apply, if_neg (Ne.symm hjj)] at hj
        exact absurd hj (mul_ne_zero hμ (zpow_ne_zero _ hγ))
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; rw [h1]; simp [h2]
      · rw [single_apply, single_apply, if_neg (Ne.symm hi),
          if_neg (by rcases hε with rfl | rfl <;> omega)]; ring
  rw [core]
  rcases hε with rfl | rfl
  · have : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by push_cast at hs; linear_combination hs)
    subst this; simp
  · constructor
    · rintro ⟨h1, h2⟩
      right; refine ⟨rfl, ?_, by omega, h2⟩
      have : (s:ℂ) = 2 * j := by exact_mod_cast (show s = 2 * j by omega)
      push_cast at hs; linear_combination (hs - this) / 2
    · rintro (⟨h, -⟩ | ⟨-, -, h3, h4⟩)
      · norm_num at h
      · exact ⟨by omega, h4⟩

/-- Theorem thm:aut-classes (B)(ii), orientation-preserving part: for `B = B_{p,β}` (`β_p = 1`),
`μφ_γ(B) = B` iff `μ = γ^{-p}` and `γ^{i} = 1` for all `i ∈ supp B - p`. -/
theorem aut_classes_Bii_plus (γ μ : ℂ) (hγ : γ ≠ 0) (B : ℤ →₀ ℂ) (p : ℤ) (hp : B p = 1) :
    (∀ j, μ * γ ^ j * B j = B (1 * j + 0)) ↔ (μ * γ ^ p = 1 ∧ ∀ j, B j ≠ 0 → γ ^ (j - p) = 1) := by
  simp only [one_mul, add_zero]
  constructor
  · intro h
    have h1 : μ * γ ^ p = 1 := by have := h p; rw [hp, mul_one] at this; exact this
    refine ⟨h1, fun j hj => ?_⟩
    have h2 : μ * γ ^ j = 1 := mul_right_cancel₀ hj (by rw [one_mul]; exact h j)
    have hμ : μ ≠ 0 := left_ne_zero_of_mul_eq_one h1
    rw [zpow_sub₀ hγ, div_eq_one_iff_eq (zpow_ne_zero _ hγ)]
    exact mul_left_cancel₀ hμ (h2.trans h1.symm)
  · rintro ⟨h1, h2⟩ j
    by_cases hj : B j = 0
    · simp [hj]
    · have := h2 j hj
      rw [zpow_sub₀ hγ, div_eq_one_iff_eq (zpow_ne_zero _ hγ)] at this
      rw [this, h1, one_mul]

/-- Theorem thm:aut-classes (B)(ii), orientation-reversing part: for `B = B_{p,β}` of width `d`,
`μt^sφ_{-1,γ}(B) = B` iff `s = 2p + d`, `γ^d = 1`, `μ = γ^{-p-d}` and `β_i = γ^{-i}β_{d-i}`. -/
theorem aut_classes_Bii_minus (γ μ : ℂ) (hγ : γ ≠ 0) (hμ : μ ≠ 0) (B : ℤ →₀ ℂ) (p d s : ℤ)
    (hB : HasWin B p d) (hp : B p = 1) (hpd : B (p + d) = 1) :
    (∀ j, μ * γ ^ j * B j = B ((-1) * j + s)) ↔
      (s = 2 * p + d ∧ γ ^ d = 1 ∧ μ * γ ^ (p + d) = 1 ∧ ∀ i, B (p + i) = γ ^ (-i) * B (p + d - i)) := by
  obtain ⟨-, -, hs⟩ := hB
  constructor
  · intro h
    have hsupp : ∀ j, B j ≠ 0 → B (-j + s) ≠ 0 := by
      intro j hj; rw [← show B ((-1) * j + s) = B (-j + s) by ring_nf, ← h j]
      exact mul_ne_zero (mul_ne_zero hμ (zpow_ne_zero _ hγ)) hj
    have a1 := hs _ (hsupp p (by rw [hp]; exact one_ne_zero))
    have a2 := hs _ (hsupp (p + d) (by rw [hpd]; exact one_ne_zero))
    have hs' : s = 2 * p + d := by omega
    subst hs'
    have e1 : μ * γ ^ p = 1 := by
      have := h p; rw [hp, mul_one, show (-1) * p + (2 * p + d) = p + d by ring, hpd] at this; exact this
    have e2 : μ * γ ^ (p + d) = 1 := by
      have := h (p + d); rw [hpd, mul_one, show (-1) * (p + d) + (2 * p + d) = p by ring, hp] at this
      exact this
    refine ⟨rfl, ?_, e2, fun i => ?_⟩
    · rw [zpow_add₀ hγ] at e2
      have : μ * γ ^ p * γ ^ d = 1 := by rw [← e2]; ring
      rw [e1, one_mul] at this; exact this
    · have := h (p + d - i)
      rw [show (-1) * (p + d - i) + (2 * p + d) = p + i by ring] at this
      rw [← this, show p + d - i = (p + d) + (-i) by ring, zpow_add₀ hγ]
      linear_combination (γ ^ (-i) * B (p + d + -i)) * e2
  · rintro ⟨rfl, -, h2, h3⟩ j
    have := h3 (p + d - j)
    rw [show p + (p + d - j) = (-1) * j + (2 * p + d) by ring,
      show p + d - (p + d - j) = j by ring] at this
    rw [this, show -(p + d - j) = j + -(p + d) by ring, zpow_add₀ hγ, zpow_neg,
      eq_inv_of_mul_eq_one_left h2]; ring

/-! ### Theorem thm:aut-classes (C): monomial `A = ct^m` -/

lemma mono_fix (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (γ c : ℂ) (hc : c ≠ 0) (m : ℤ) :
    (ε:ℂ) • phiE ε γ (single m c) = single m c ↔ ε = 1 ∧ γ ^ m = 1 := by
  rw [phiE_single, smul_single, Finsupp.single_eq_single_iff]
  rcases hε with rfl | rfl
  · simp only [one_mul, Int.cast_one, one_smul, true_and, mul_eq_zero, hc, false_or, and_false, or_false]
    constructor
    · intro h; exact mul_left_cancel₀ hc (by rw [mul_one]; exact h)
    · intro h; rw [h, mul_one]
  · simp only [Int.reduceNeg, neg_mul, one_mul, Int.cast_neg, Int.cast_one, neg_eq_zero,
      mul_eq_zero, hc, false_or, and_false, or_false, Int.reduceNeg, reduceCtorEq, false_and,
      iff_false, not_and]
    intro hm h
    have : m = 0 := by omega
    subst this
    simp at h; exact hc (by linear_combination -h/2)

/-- Theorem thm:aut-classes (C): for `u = ct^m + Bη`, `exp(ad kη)σ_{ε,s,γ,μ} ∈ Aut W_u(a,-1)`
iff `ε = 1`, `γ^m = 1` (`γ ∈ U_{|m|}`) and `μφ_γ(B) - D_a(kct^m) = B`. -/
theorem aut_classes_C (a : ℂ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hs : (s:ℂ) + a = ε * a) (c : ℂ) (hc : c ≠ 0) (m : ℤ) (B : ℤ →₀ ℂ) :
    (∀ x y, Ek a k (sig ε s γ μ (dotU (witt (single m c) + eta B) x y)) =
        dotU (witt (single m c) + eta B) (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y))) ↔
      (ε = 1 ∧ γ ^ m = 1 ∧ μ • phiE 1 γ B - DL a (lmul k (single m c)) = B) := by
  rw [TPAut_minus1_L a k ε s γ μ hε hγ, mono_fix ε hε γ c hc m]
  constructor
  · rintro ⟨⟨rfl, hγm⟩, h2⟩
    have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by push_cast at hs; linear_combination hs)
    subst hs0
    rw [shiftL_zero, (mono_fix 1 (Or.inl rfl) γ c hc m).2 ⟨rfl, hγm⟩, lmul_comm] at h2
    exact ⟨rfl, hγm, h2⟩
  · rintro ⟨rfl, hγm, h2⟩
    have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by push_cast at hs; linear_combination hs)
    subst hs0
    refine ⟨⟨rfl, hγm⟩, ?_⟩
    rw [shiftL_zero, (mono_fix 1 (Or.inl rfl) γ c hc m).2 ⟨rfl, hγm⟩, lmul_comm]; exact h2

/-- Theorem thm:aut-classes (C), the table: `u = ct^m`, `a ∉ ℤ`: `{σ_{1,0,γ,μ} : γ ∈ U_{|m|}}`. -/
theorem aut_classes_C1 (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ)
    (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hs : (s:ℂ) + a = ε * a) (c : ℂ) (hc : c ≠ 0) (m : ℤ) :
    (∀ x y, Ek a k (sig ε s γ μ (dotU (witt (single m c) + eta 0) x y)) =
        dotU (witt (single m c) + eta 0) (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y))) ↔
      (ε = 1 ∧ γ ^ m = 1 ∧ k = 0) := by
  rw [aut_classes_C a k ε s γ μ hε hγ hs c hc m]
  simp only [map_zero, smul_zero, zero_sub, neg_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [← lmul_mono_cancel k m c hc, DL_ker_zero a ha _ h3, lmul_zero_left]
  · rintro ⟨h1, h2, rfl⟩; exact ⟨h1, h2, by rw [lmul_zero_left, map_zero]⟩

/-- Theorem thm:aut-classes (C), the table: `u = ct^m`, `a = A0 ∈ ℤ`:
`{exp(κ ad I_{-a-m})σ_{1,0,γ,μ} : γ ∈ U_{|m|}}`. -/
theorem aut_classes_C2 (A0 : ℤ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ)
    (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hs : (s:ℂ) + A0 = ε * A0) (c : ℂ) (hc : c ≠ 0) (m : ℤ) :
    (∀ x y, Ek (A0:ℂ) k (sig ε s γ μ (dotU (witt (single m c) + eta 0) x y)) =
        dotU (witt (single m c) + eta 0) (Ek (A0:ℂ) k (sig ε s γ μ x)) (Ek (A0:ℂ) k (sig ε s γ μ y))) ↔
      (ε = 1 ∧ γ ^ m = 1 ∧ k = single (-A0 - m) (k (-A0 - m))) := by
  rw [aut_classes_C (A0:ℂ) k ε s γ μ hε hγ hs c hc m]
  simp only [map_zero, smul_zero, zero_sub, neg_eq_zero]
  have := der_classes_C2 A0 c hc m 0 0 k
  simp only [lmul_zero_left, map_zero, true_and, lmul_zero_right, zero_add, smul_zero] at this
  rw [this]
  simp

/-- Theorem thm:aut-classes (C), the table: `u = ct^m + t^{-a}η`, `a = A0 ∈ ℤ`:
`{exp(κ ad I_{-a-m})σ_{1,0,γ,γ^a} : γ ∈ U_{|m|}}`. -/
theorem aut_classes_C3 (A0 : ℤ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ)
    (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hs : (s:ℂ) + A0 = ε * A0) (c : ℂ) (hc : c ≠ 0) (m : ℤ) :
    (∀ x y, Ek (A0:ℂ) k (sig ε s γ μ (dotU (witt (single m c) + eta (single (-A0) 1)) x y)) =
        dotU (witt (single m c) + eta (single (-A0) 1)) (Ek (A0:ℂ) k (sig ε s γ μ x))
          (Ek (A0:ℂ) k (sig ε s γ μ y))) ↔
      (ε = 1 ∧ γ ^ m = 1 ∧ μ * γ ^ (-A0) = 1 ∧ k = single (-A0 - m) (k (-A0 - m))) := by
  rw [aut_classes_C (A0:ℂ) k ε s γ μ hε hγ hs c hc m]
  have ephi : μ • phiE 1 γ (single (-A0) (1:ℂ)) = single (-A0) (μ * γ ^ (-A0)) := by
    rw [phiE_single, smul_single, one_mul, one_mul, smul_eq_mul]
  rw [ephi]
  have hker := der_classes_C2 A0 c hc m 0 0 k
  simp only [lmul_zero_left, map_zero, true_and, lmul_zero_right, zero_add, smul_zero,
    Finsupp.coe_zero, Pi.zero_apply, single_zero] at hker
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hc0 : μ * γ ^ (-A0) = 1 := by
      have := congrArg (fun Y : ℤ →₀ ℂ => Y (-A0)) h3
      simp only [Finsupp.sub_apply, DL_apply, single_eq_same] at this
      push_cast at this; simpa using this
    rw [hc0, sub_eq_self] at h3
    exact ⟨h1, h2, hc0, hker.1 h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [h3, hker.2 h4, sub_zero]⟩

/-- Remark rem:standard: `Aut W_{(1,0)}(a,-1) = {σ_{1,0,γ,μ}} ≅ (ℂ^*)²` for `a ∉ ℤ`. -/
theorem rem_standard_aut (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ)
    (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hs : (s:ℂ) + a = ε * a) :
    (∀ x y, Ek a k (sig ε s γ μ (dotU (witt (single 0 1) + eta 0) x y)) =
        dotU (witt (single 0 1) + eta 0) (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y))) ↔
      (ε = 1 ∧ k = 0) := by
  rw [aut_classes_C1 a ha k ε s γ μ hε hγ hs 1 one_ne_zero 0]; simp

/-! ### Lemma lem:HA -/

lemma zpow_eq_one_iff_dvd (γ : ℂ) (hγ : γ ≠ 0) (i : ℤ) :
    γ ^ i = 1 ↔ (orderOf (Units.mk0 γ hγ) : ℤ) ∣ i := by
  rw [orderOf_dvd_iff_zpow_eq_one]
  constructor
  · intro h; ext; simp [h]
  · intro h; have := congrArg Units.val h; simpa using this

lemma zpow_all_iff_gcd (S : Finset ℤ) (γ : ℂ) (hγ : γ ≠ 0) :
    (∀ i ∈ S, γ ^ i = 1) ↔ γ ^ (S.gcd id) = 1 := by
  rw [zpow_eq_one_iff_dvd γ hγ, Finset.dvd_gcd_iff]
  simp only [id, ← zpow_eq_one_iff_dvd γ hγ]

/-- Lemma lem:HA: `H_A^+ = U_g`, `g = gcd(supp A)`. -/
theorem lem_HA_plus (A : ℤ →₀ ℂ) (γ : ℂ) (hγ : γ ≠ 0) :
    phiE 1 γ A = A ↔ γ ^ (A.support.gcd id) = 1 := by
  rw [← zpow_all_iff_gcd _ γ hγ]
  have key : ∀ j, phiE 1 γ A j = γ ^ j * A j := fun j => by
    have := phiE_apply_mul 1 (Or.inl rfl) γ A j; rwa [one_mul] at this
  constructor
  · intro h i hi
    have := key i; rw [h] at this
    exact (mul_left_eq_self₀.1 this.symm).resolve_right (Finsupp.mem_support_iff.1 hi)
  · intro h; ext j; rw [key]
    by_cases hj : A j = 0
    · simp [hj]
    · rw [h j (Finsupp.mem_support_iff.2 hj), one_mul]

/-- Lemma lem:HA: `γ ∈ H_A^-` iff `α_j = -γ^{-j}α_{-j}` for all `j`. -/
theorem lem_HA_minus (A : ℤ →₀ ℂ) (γ : ℂ) :
    ((-1 : ℤ) : ℂ) • phiE (-1) γ A = A ↔ ∀ j, A j = -(γ ^ (-j) * A (-j)) := by
  have key : ∀ j, phiE (-1) γ A j = γ ^ (-j) * A (-j) := fun j => by
    have := phiE_apply_mul (-1) (Or.inr rfl) γ A (-j); rwa [show (-1) * -j = j by ring] at this
  constructor
  · intro h j
    have := congrArg (fun Y : ℤ →₀ ℂ => Y j) h
    simp only [Finsupp.smul_apply, key, smul_eq_mul] at this; push_cast at this
    linear_combination -this
  · intro h; ext j
    simp only [Finsupp.smul_apply, key, smul_eq_mul]; push_cast
    linear_combination -(h j)

/-- Lemma lem:HA: `H_A^- = γ₀H_A^+` for `γ₀ ∈ H_A^-`. -/
theorem lem_HA_coset (A : ℤ →₀ ℂ) (γ γ0 : ℂ) (hγ : γ ≠ 0) (hγ0 : γ0 ≠ 0)
    (h : ((-1 : ℤ) : ℂ) • phiE (-1) γ A = A) (h0 : ((-1 : ℤ) : ℂ) • phiE (-1) γ0 A = A) :
    phiE 1 (γ / γ0) A = A := by
  rw [lem_HA_minus] at h h0
  have key : ∀ j, phiE 1 (γ / γ0) A j = (γ / γ0) ^ j * A j := fun j => by
    have := phiE_apply_mul 1 (Or.inl rfl) (γ / γ0) A j; rwa [one_mul] at this
  ext j; rw [key]
  by_cases hj : A j = 0
  · simp [hj]
  · have e1 := h j; have e2 := h0 j
    have hz : A (-j) ≠ 0 := by intro hz; rw [hz, mul_zero, neg_zero] at e1; exact hj e1
    have e3 : γ ^ (-j) = γ0 ^ (-j) := mul_right_cancel₀ hz (by linear_combination e1 - e2)
    have e4 : γ ^ j = γ0 ^ j := by rw [zpow_neg, zpow_neg] at e3; exact inv_injective e3
    rw [div_zpow, e4, div_self (zpow_ne_zero _ hγ0), one_mul]

/-! ### Theorem thm:aut-classes (D): `wid(A) ≥ 1`, `B ∈ ℂ[t^{±1}]_J` -/

lemma phiE1_apply (γ : ℂ) (Y : ℤ →₀ ℂ) (j : ℤ) : phiE 1 γ Y j = γ ^ j * Y j := by
  have := phiE_apply_mul 1 (Or.inl rfl) γ Y j; rwa [one_mul] at this

lemma inJ_phi {j0 d : ℤ} {B : ℤ →₀ ℂ} (h : InJ j0 d B) (γ μ : ℂ) : InJ j0 d (μ • phiE 1 γ B) := by
  intro j hj; apply h j; intro h0; apply hj; simp [phiE1_apply, h0]

/-- Theorem thm:aut-classes (D), orientation-preserving part: `exp(ad kη)σ_{1,0,γ,μ}` is an
automorphism of `W_{(A,B)}(a,-1)` iff `γ ∈ H_A^+`, `k = 0` and `μγ^jβ_j = β_j` for all `j`. -/
theorem aut_classes_D_plus (a : ℂ) (k : ℤ →₀ ℂ) (s : ℤ) (γ μ : ℂ) (hγ : γ ≠ 0)
    (hs : (s:ℂ) + a = 1 * a) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B : ℤ →₀ ℂ) (hBJ : InJ j0 d B) :
    (∀ x y, Ek a k (sig 1 s γ μ (dotU (witt A + eta B) x y)) =
        dotU (witt A + eta B) (Ek a k (sig 1 s γ μ x)) (Ek a k (sig 1 s γ μ y))) ↔
      (phiE 1 γ A = A ∧ k = 0 ∧ μ • phiE 1 γ B = B) := by
  have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by push_cast at hs; linear_combination hs)
  subst hs0
  rw [TPAut_minus1_L a k 1 0 γ μ (Or.inl rfl) hγ, shiftL_zero, Int.cast_one, one_smul]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    have hk : k = 0 := by
      apply window_unique a A m0 d j0 hA hd hJ k
      have : DL a (lmul k A) = μ • phiE 1 γ B - B := by
        have h3 := sub_eq_iff_eq_add.1 h2; rw [lmul_comm, h3]; abel
      rw [this]; exact inJ_sub (inJ_phi hBJ γ μ) hBJ
    subst hk
    rw [lmul_zero_right, map_zero, sub_zero] at h2
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, rfl, h3⟩
    exact ⟨h1, by rw [lmul_zero_right, map_zero, sub_zero, h3]⟩

/-- Theorem thm:aut-classes (D), orientation-reversing part: `exp(ad kη)σ_{-1,s,γ,μ}` is an
automorphism iff `γ ∈ H_A^-` and `D_a(kA) = μt^sB(γt^{-1}) - B` (equivalently
`π_J(μt^sB(γt^{-1})) = B`). -/
theorem aut_classes_D_minus (a : ℂ) (k : ℤ →₀ ℂ) (s : ℤ) (γ μ : ℂ) (hγ : γ ≠ 0)
    (A B : ℤ →₀ ℂ) :
    (∀ x y, Ek a k (sig (-1) s γ μ (dotU (witt A + eta B) x y)) =
        dotU (witt A + eta B) (Ek a k (sig (-1) s γ μ x)) (Ek a k (sig (-1) s γ μ y))) ↔
      (((-1 : ℤ) : ℂ) • phiE (-1) γ A = A ∧ DL a (lmul k A) = shiftL s (μ • phiE (-1) γ B) - B) := by
  rw [TPAut_minus1_L a k (-1) s γ μ (Or.inr rfl) hγ]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1] at h2
    exact ⟨h1, by have h3 := sub_eq_iff_eq_add.1 h2; rw [lmul_comm, h3]; abel⟩
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1, lmul_comm, h2]; abel

/-- the parameter `k` in (D) is unique (Lemma lem:window). -/
theorem aut_classes_D_k_unique (a : ℂ) (A : ℤ →₀ ℂ) (m0 d : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (k k' X : ℤ →₀ ℂ) (h : DL a (lmul k A) = X) (h' : DL a (lmul k' A) = X) : k = k' := by
  obtain ⟨j0, hJ⟩ := exists_admissible a d hd
  have : DL a (lmul (k - k') A) = 0 := by rw [lmul_sub_left, map_sub, h, h', sub_self]
  exact sub_eq_zero.1 (window_unique a A m0 d j0 hA hd hJ _ (by rw [this]; intro j hj; simp at hj))

/-- the stabilizer condition for `B` with a fixed `j₁ ∈ supp B`. -/
lemma stabB_iff (γ μ : ℂ) (hγ : γ ≠ 0) (B : ℤ →₀ ℂ) (j1 : ℤ) (hj1 : B j1 ≠ 0) :
    μ • phiE 1 γ B = B ↔ (μ = γ ^ (-j1) ∧ ∀ j ∈ B.support, γ ^ (j - j1) = 1) := by
  have coef : μ • phiE 1 γ B = B ↔ ∀ j, μ * γ ^ j * B j = B j := by
    constructor
    · intro h j; have := congrArg (fun Y : ℤ →₀ ℂ => Y j) h
      simp only [Finsupp.smul_apply, phiE1_apply, smul_eq_mul] at this; linear_combination this
    · intro h; ext j; simp only [Finsupp.smul_apply, phiE1_apply, smul_eq_mul]; linear_combination h j
  rw [coef]
  constructor
  · intro h
    have h1 : μ * γ ^ j1 = 1 := mul_right_cancel₀ hj1 (by rw [one_mul]; exact h j1)
    have hμ : μ = γ ^ (-j1) := by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1
    refine ⟨hμ, fun j hj => ?_⟩
    have h2 : μ * γ ^ j = 1 := mul_right_cancel₀ (Finsupp.mem_support_iff.1 hj) (by rw [one_mul]; exact h j)
    rw [hμ, ← zpow_add₀ hγ] at h2
    rw [show j - j1 = -j1 + j by ring]; exact h2
  · rintro ⟨hμ, h⟩ j
    by_cases hj : B j = 0
    · simp [hj]
    · have := h j (Finsupp.mem_support_iff.2 hj)
      rw [hμ, ← zpow_add₀ hγ, show -j1 + j = j - j1 by ring, this, one_mul]

/-- Theorem thm:aut-classes (D), the count: for `wid(A) ≥ 1` and `B ≠ 0`, the orientation-preserving
automorphisms `σ_{1,0,γ,μ}` (with `γ ∈ H_A^+`, `μγ^jβ_j = β_j`) form a set of exactly
`g' = gcd(g, {j - j₁ : j ∈ supp B})` elements, `g = gcd(supp A)`. -/
theorem aut_classes_D_count (A B : ℤ →₀ ℂ) (hA : TwoPt A) (j1 : ℤ) (hj1 : B j1 ≠ 0) :
    Nat.card {p : ℂ × ℂ // p.1 ≠ 0 ∧ phiE 1 p.1 A = A ∧ p.2 • phiE 1 p.1 B = B} =
      ((insert (A.support.gcd id) (B.support.image (fun j => j - j1))).gcd id).natAbs := by
  set S := insert (A.support.gcd id) (B.support.image (fun j => j - j1))
  set G := S.gcd id
  -- `g ≠ 0`, hence `G ≠ 0`
  have hg : A.support.gcd id ≠ 0 := by
    intro h0
    rw [Finset.gcd_eq_zero_iff] at h0
    obtain ⟨i, j, hij, hi, hj⟩ := hA
    have := h0 i (Finsupp.mem_support_iff.2 hi); have := h0 j (Finsupp.mem_support_iff.2 hj)
    simp only [id] at *; omega
  have hG : G ≠ 0 := by
    intro h0; rw [Finset.gcd_eq_zero_iff] at h0
    exact hg (h0 _ (Finset.mem_insert_self _ _))
  have hG0 : 0 ≤ G := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  set n := G.natAbs
  have hn : 0 < n := Int.natAbs_pos.2 hG
  have hGn : G = (n : ℤ) := (Int.natAbs_of_nonneg hG0).symm
  -- the condition in terms of `γ`
  have cond : ∀ γ μ : ℂ, (γ ≠ 0 ∧ phiE 1 γ A = A ∧ μ • phiE 1 γ B = B) ↔ (γ ^ n = 1 ∧ μ = γ ^ (-j1)) := by
    intro γ μ
    constructor
    · rintro ⟨hγ, hA', hB'⟩
      rw [lem_HA_plus A γ hγ] at hA'
      obtain ⟨hμ, hBs⟩ := (stabB_iff γ μ hγ B j1 hj1).1 hB'
      refine ⟨?_, hμ⟩
      have : γ ^ G = 1 := by
        rw [← zpow_all_iff_gcd S γ hγ]
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hA'
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi; exact hBs j hj
      rw [hGn, zpow_natCast] at this; exact this
    · rintro ⟨hγn, hμ⟩
      have hγ : γ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hγn; exact zero_ne_one hγn
      have hall : ∀ i ∈ S, γ ^ i = 1 := by
        rw [zpow_all_iff_gcd S γ hγ, show S.gcd id = (n:ℤ) from hGn, zpow_natCast]; exact hγn
      refine ⟨hγ, (lem_HA_plus A γ hγ).2 (hall _ (Finset.mem_insert_self _ _)), ?_⟩
      refine (stabB_iff γ μ hγ B j1 hj1).2 ⟨hμ, fun j hj => hall _ ?_⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩)
  -- bijection with the `n`-th roots of unity
  let e : {p : ℂ × ℂ // p.1 ≠ 0 ∧ phiE 1 p.1 A = A ∧ p.2 • phiE 1 p.1 B = B} ≃
      {γ : ℂ // γ ∈ Polynomial.nthRootsFinset n (1 : ℂ)} :=
    { toFun := fun p => ⟨p.1.1, (Polynomial.mem_nthRootsFinset hn 1).2 ((cond _ _).1 p.2).1⟩
      invFun := fun γ => ⟨(γ.1, γ.1 ^ (-j1)),
        (cond _ _).2 ⟨(Polynomial.mem_nthRootsFinset hn 1).1 γ.2, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨γ, μ⟩, hp⟩
        have := ((cond _ _).1 hp).2
        simp only at this
        ext <;> simp [this]
      right_inv := by rintro ⟨γ, hγ⟩; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    (Complex.isPrimitiveRoot_exp n (by omega)).card_nthRootsFinset]

end Wab
