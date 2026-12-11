/-
  PART 4: Laurent-polynomial infrastructure for §§4–5 and Lemma lem:window.
  * `DL c` = `D_c` on `ℂ[t^{±1}]` (`t^j ↦ (j+c)t^j`), Leibniz rule;
  * extreme coefficients of products, `ℂ[t^{±1}]` has no zero divisors, cancellation;
  * width: a product of a non-zero polynomial and a non-monomial is a non-monomial;
    `ker D_c` contains no non-monomial;
  * Lemma lem:window (uniqueness and existence): `ℂ[t^{±1}] = ℂ[t^{±1}]_J ⊕ D_a(A·ℂ[t^{±1}])`.
-/
import WabLean.P3TPAut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-! ### `D_c` on Laurent polynomials -/

/-- `D_c(t^j) = (j+c) t^j`. -/
noncomputable def DL (c : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := MopB c (single 0 1)

lemma DL_apply (c : ℂ) (Y : ℤ →₀ ℂ) (N : ℤ) : DL c Y N = ((N:ℂ) + c) * Y N := by
  simp [DL, MopB_coef]

lemma DL_single (c : ℂ) (j : ℤ) (x : ℂ) : DL c (single j x) = single j (((j:ℂ) + c) * x) := by
  ext N; rw [DL_apply]; simp only [single_apply]; split_ifs with h <;> simp_all

/-! ### Products -/

lemma lmul_single_left (i : ℤ) (c : ℂ) (X : ℤ →₀ ℂ) (N : ℤ) :
    lmul (single i c) X N = c * X (N - i) := by
  rw [lmul_coef, Finsupp.sum_single_index]; simp

lemma lmul_single_single (i j : ℤ) (c d : ℂ) : lmul (single i c) (single j d) = single (i + j) (c * d) := by
  ext N; rw [lmul_single_left]; simp only [single_apply]
  split_ifs with h1 h2 h2 <;> first | ring1 | (exfalso; omega) | simp

lemma lmul_one_left (X : ℤ →₀ ℂ) : lmul (single 0 1) X = X := by
  ext N; rw [lmul_single_left]; simp

lemma lmul_assoc (R X Y : ℤ →₀ ℂ) : lmul (lmul R X) Y = lmul R (lmul X Y) := by
  apply witt_injective
  rw [← st_ww, ← st_ww, ← st_ww, ← st_ww, st_assoc]

lemma lmul_sub_left (R R' X : ℤ →₀ ℂ) : lmul (R - R') X = lmul R X - lmul R' X := by
  simp [lmul, map_sub]
lemma lmul_sub_right (R X X' : ℤ →₀ ℂ) : lmul R (X - X') = lmul R X - lmul R X' := by
  simp [lmul, map_sub]
lemma lmul_neg_left (R X : ℤ →₀ ℂ) : lmul (-R) X = - lmul R X := by simp [lmul, map_neg]

/-- coefficient of a product above the sum of upper bounds -/
lemma lmul_top_le (R X : ℤ →₀ ℂ) (m n : ℤ) (hR : ∀ j, R j ≠ 0 → j ≤ m) (hX : ∀ j, X j ≠ 0 → j ≤ n) :
    lmul R X (m + n) = R m * X n ∧ ∀ N, m + n < N → lmul R X N = 0 := by
  constructor
  · rw [lmul_coef, Finsupp.sum]
    by_cases hm : R m = 0
    · rw [hm, zero_mul]
      apply Finset.sum_eq_zero; intro j hj
      have h1 := hR j (Finsupp.mem_support_iff.1 hj)
      rcases lt_or_eq_of_le h1 with h | h
      · have : X (m + n - j) = 0 := by by_contra hc; have := hX _ hc; omega
        simp [this]
      · subst h; exact absurd hm (Finsupp.mem_support_iff.1 hj)
    rw [Finset.sum_eq_single m]
    · simp
    · intro j hj hjm
      have h1 := hR j (Finsupp.mem_support_iff.1 hj)
      have : X (m + n - j) = 0 := by by_contra hc; have := hX _ hc; omega
      simp [this]
    · intro h; exact absurd (Finsupp.mem_support_iff.2 hm) h
  · intro N hN
    rw [lmul_coef, Finsupp.sum]
    apply Finset.sum_eq_zero; intro j hj
    have h1 := hR j (Finsupp.mem_support_iff.1 hj)
    have : X (N - j) = 0 := by by_contra hc; have := hX _ hc; omega
    simp [this]

lemma lmul_bot_ge (R X : ℤ →₀ ℂ) (m n : ℤ) (hR : ∀ j, R j ≠ 0 → m ≤ j) (hX : ∀ j, X j ≠ 0 → n ≤ j) :
    lmul R X (m + n) = R m * X n ∧ ∀ N, N < m + n → lmul R X N = 0 := by
  constructor
  · rw [lmul_coef, Finsupp.sum]
    by_cases hm : R m = 0
    · rw [hm, zero_mul]
      apply Finset.sum_eq_zero; intro j hj
      have h1 := hR j (Finsupp.mem_support_iff.1 hj)
      rcases lt_or_eq_of_le h1 with h | h
      · have : X (m + n - j) = 0 := by by_contra hc; have := hX _ hc; omega
        simp [this]
      · subst h; exact absurd hm (Finsupp.mem_support_iff.1 hj)
    rw [Finset.sum_eq_single m]
    · simp
    · intro j hj hjm
      have h1 := hR j (Finsupp.mem_support_iff.1 hj)
      have : X (m + n - j) = 0 := by by_contra hc; have := hX _ hc; omega
      simp [this]
    · intro h; exact absurd (Finsupp.mem_support_iff.2 hm) h
  · intro N hN
    rw [lmul_coef, Finsupp.sum]
    apply Finset.sum_eq_zero; intro j hj
    have h1 := hR j (Finsupp.mem_support_iff.1 hj)
    have : X (N - j) = 0 := by by_contra hc; have := hX _ hc; omega
    simp [this]

/-- upper and lower degree of a non-zero Laurent polynomial -/
noncomputable def dtop (R : ℤ →₀ ℂ) : ℤ := if h : R.support.Nonempty then R.support.max' h else 0
noncomputable def dbot (R : ℤ →₀ ℂ) : ℤ := if h : R.support.Nonempty then R.support.min' h else 0

lemma dtop_spec (R : ℤ →₀ ℂ) (hR : R ≠ 0) : R (dtop R) ≠ 0 ∧ ∀ j, R j ≠ 0 → j ≤ dtop R := by
  have h : R.support.Nonempty := support_nonempty_iff.2 hR
  simp only [dtop, h, dite_true]
  exact ⟨Finsupp.mem_support_iff.1 (R.support.max'_mem h),
    fun j hj => R.support.le_max' j (Finsupp.mem_support_iff.2 hj)⟩

lemma dbot_spec (R : ℤ →₀ ℂ) (hR : R ≠ 0) : R (dbot R) ≠ 0 ∧ ∀ j, R j ≠ 0 → dbot R ≤ j := by
  have h : R.support.Nonempty := support_nonempty_iff.2 hR
  simp only [dbot, h, dite_true]
  exact ⟨Finsupp.mem_support_iff.1 (R.support.min'_mem h),
    fun j hj => R.support.min'_le j (Finsupp.mem_support_iff.2 hj)⟩

lemma dbot_le_dtop (R : ℤ →₀ ℂ) (hR : R ≠ 0) : dbot R ≤ dtop R :=
  (dtop_spec R hR).2 _ (dbot_spec R hR).1

/-- `ℂ[t^{±1}]` has no zero divisors. -/
lemma lmul_ne_zero (R X : ℤ →₀ ℂ) (hR : R ≠ 0) (hX : X ≠ 0) : lmul R X ≠ 0 := by
  intro h
  have := (lmul_top_le R X _ _ (dtop_spec R hR).2 (dtop_spec X hX).2).1
  rw [h] at this
  exact mul_ne_zero (dtop_spec R hR).1 (dtop_spec X hX).1 (by simpa using this.symm)

lemma lmul_eq_zero_iff (R X : ℤ →₀ ℂ) : lmul R X = 0 ↔ R = 0 ∨ X = 0 := by
  constructor
  · intro h; by_contra hc; push Not at hc; exact lmul_ne_zero R X hc.1 hc.2 h
  · rintro (h | h) <;> simp [h, lmul_zero_left, lmul_zero_right]

lemma lmul_cancel_left (R X Y : ℤ →₀ ℂ) (hR : R ≠ 0) (h : lmul R X = lmul R Y) : X = Y := by
  have : lmul R (X - Y) = 0 := by rw [lmul_sub_right, h, sub_self]
  rcases (lmul_eq_zero_iff _ _).1 this with h' | h'
  · exact absurd h' hR
  · exact sub_eq_zero.1 h'

/-! ### Leibniz rule -/

lemma DL_lmul (c c' : ℂ) (R X : ℤ →₀ ℂ) :
    DL (c + c') (lmul R X) = lmul (DL c R) X + lmul R (DL c' X) := by
  induction R using Finsupp.induction_linear with
  | zero => simp [lmul_zero_left]
  | add f g hf hg => simp only [lmul_add_left, map_add, hf, hg]; abel
  | single i x =>
    ext N
    simp only [Finsupp.add_apply, DL_apply, DL_single, lmul_single_left]
    push_cast; ring

/-! ### Width -/

/-- `R` has width `≥ 1` (is not a monomial). -/
def TwoPt (R : ℤ →₀ ℂ) : Prop := ∃ i j, i < j ∧ R i ≠ 0 ∧ R j ≠ 0

lemma TwoPt.ne_zero {R : ℤ →₀ ℂ} (h : TwoPt R) : R ≠ 0 := by
  obtain ⟨i, j, -, hi, -⟩ := h; intro hR; simp [hR] at hi

lemma twoPt_iff (R : ℤ →₀ ℂ) (hR : R ≠ 0) : TwoPt R ↔ dbot R < dtop R := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    have := (dbot_spec R hR).2 i hi; have := (dtop_spec R hR).2 j hj; omega
  · intro h; exact ⟨_, _, h, (dbot_spec R hR).1, (dtop_spec R hR).1⟩

/-- extreme coefficients of a product -/
lemma lmul_dtop (R X : ℤ →₀ ℂ) (hR : R ≠ 0) (hX : X ≠ 0) :
    lmul R X (dtop R + dtop X) = R (dtop R) * X (dtop X) ∧ ∀ N, dtop R + dtop X < N → lmul R X N = 0 :=
  lmul_top_le R X _ _ (dtop_spec R hR).2 (dtop_spec X hX).2

lemma lmul_dbot (R X : ℤ →₀ ℂ) (hR : R ≠ 0) (hX : X ≠ 0) :
    lmul R X (dbot R + dbot X) = R (dbot R) * X (dbot X) ∧ ∀ N, N < dbot R + dbot X → lmul R X N = 0 :=
  lmul_bot_ge R X _ _ (dbot_spec R hR).2 (dbot_spec X hX).2

lemma dtop_lmul (R X : ℤ →₀ ℂ) (hR : R ≠ 0) (hX : X ≠ 0) : dtop (lmul R X) = dtop R + dtop X := by
  have hP := lmul_ne_zero R X hR hX
  have h1 := lmul_dtop R X hR hX
  have a1 := (dtop_spec _ hP).2 _ (by rw [h1.1]; exact mul_ne_zero (dtop_spec R hR).1 (dtop_spec X hX).1)
  have a2 : dtop (lmul R X) ≤ dtop R + dtop X := by
    by_contra hc; push Not at hc; exact (dtop_spec _ hP).1 (h1.2 _ hc)
  omega

lemma dbot_lmul (R X : ℤ →₀ ℂ) (hR : R ≠ 0) (hX : X ≠ 0) : dbot (lmul R X) = dbot R + dbot X := by
  have hP := lmul_ne_zero R X hR hX
  have h1 := lmul_dbot R X hR hX
  have a1 := (dbot_spec _ hP).2 _ (by rw [h1.1]; exact mul_ne_zero (dbot_spec R hR).1 (dbot_spec X hX).1)
  have a2 : dbot R + dbot X ≤ dbot (lmul R X) := by
    by_contra hc; push Not at hc; exact (dbot_spec _ hP).1 (h1.2 _ hc)
  omega

/-- a non-zero multiple of a non-monomial is a non-monomial (`wid(pB) = wid p + wid B`). -/
lemma twoPt_lmul (R X : ℤ →₀ ℂ) (hR : R ≠ 0) (hX : TwoPt X) : TwoPt (lmul R X) := by
  have hX0 := hX.ne_zero
  rw [twoPt_iff _ (lmul_ne_zero R X hR hX0), dtop_lmul R X hR hX0, dbot_lmul R X hR hX0]
  have := (twoPt_iff X hX0).1 hX
  have := dbot_le_dtop R hR
  omega

/-- `ker D_c` is contained in `ℂ t^{-c}`: it contains no non-monomial. -/
lemma DL_ker (c : ℂ) (Z : ℤ →₀ ℂ) (h : DL c Z = 0) : ∀ j, Z j ≠ 0 → (j:ℂ) + c = 0 := by
  intro j hj
  have := congrArg (fun Y : ℤ →₀ ℂ => Y j) h
  simp only [DL_apply, Finsupp.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_right hj

lemma DL_ker_not_twoPt (c : ℂ) (Z : ℤ →₀ ℂ) (h : DL c Z = 0) : ¬ TwoPt Z := by
  rintro ⟨i, j, hij, hi, hj⟩
  have h1 := DL_ker c Z h i hi; have h2 := DL_ker c Z h j hj
  have : (i:ℂ) = j := by linear_combination h1 - h2
  have : i = j := by exact_mod_cast this
  omega

lemma DL_ker_eq (c : ℂ) (Z : ℤ →₀ ℂ) (h : DL c Z = 0) (n : ℤ) (hn : (n:ℂ) + c = 0) :
    Z = single n (Z n) := by
  ext j
  by_cases hj : Z j = 0
  · rw [hj, single_apply]; split_ifs with h' <;> simp_all
  · have := DL_ker c Z h j hj
    have : (j:ℂ) = n := by linear_combination this - hn
    have hjn : j = n := by exact_mod_cast this
    subst hjn; simp

lemma DL_ker_zero (c : ℂ) (hc : ∀ n : ℤ, (n:ℂ) + c ≠ 0) (Z : ℤ →₀ ℂ) (h : DL c Z = 0) : Z = 0 := by
  ext j; by_contra hj; exact hc j (DL_ker c Z h j hj)

/-! ### Lemma lem:window -/

/-- `A` has width `d`, its support lies in `[m0, m0+d]` and contains both ends. -/
def HasWin (A : ℤ →₀ ℂ) (m0 d : ℤ) : Prop :=
  A m0 ≠ 0 ∧ A (m0 + d) ≠ 0 ∧ ∀ j, A j ≠ 0 → m0 ≤ j ∧ j ≤ m0 + d

/-- `J = {j0, …, j0+d-1}` is admissible: it contains every integer `n` with `n + a = 0`. -/
def Admissible (a : ℂ) (j0 d : ℤ) : Prop := ∀ n : ℤ, (n:ℂ) + a = 0 → j0 ≤ n ∧ n ≤ j0 + d - 1

/-- `B ∈ ℂ[t^{±1}]_J`. -/
def InJ (j0 d : ℤ) (B : ℤ →₀ ℂ) : Prop := ∀ j, B j ≠ 0 → j0 ≤ j ∧ j ≤ j0 + d - 1

lemma inJ_sub {j0 d : ℤ} {B B' : ℤ →₀ ℂ} (h : InJ j0 d B) (h' : InJ j0 d B') : InJ j0 d (B - B') := by
  intro j hj
  by_cases hB : B j = 0
  · apply h' j; intro hc; apply hj; simp [hB, hc]
  · exact h j hB

/-- Lemma lem:window, uniqueness: `D_a(kA) ∈ ℂ[t^{±1}]_J` implies `k = 0`. -/
theorem window_unique (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (k : ℤ →₀ ℂ) (hk : InJ j0 d (DL a (lmul k A))) : k = 0 := by
  by_contra hk0
  obtain ⟨hA0, hAd, hAs⟩ := hA
  have bT := lmul_top_le k A (dtop k) (m0 + d) (dtop_spec k hk0).2 (fun j hj => (hAs j hj).2)
  have bB := lmul_bot_ge k A (dbot k) m0 (dbot_spec k hk0).2 (fun j hj => (hAs j hj).1)
  have inJof : ∀ q, lmul k A q ≠ 0 → j0 ≤ q ∧ q ≤ j0 + d - 1 := by
    intro q hq
    by_cases hqa : (q:ℂ) + a = 0
    · exact hJ q hqa
    · apply hk q; rw [DL_apply]; exact mul_ne_zero hqa hq
  have h1 := inJof _ (by rw [bT.1]; exact mul_ne_zero (dtop_spec k hk0).1 hAd)
  have h2 := inJof _ (by rw [bB.1]; exact mul_ne_zero (dbot_spec k hk0).1 hA0)
  have := dbot_le_dtop k hk0
  omega

/-- support of `t^i · A` -/
lemma lmul_single_supp (i : ℤ) (c : ℂ) (A : ℤ →₀ ℂ) (m0 d : ℤ) (hA : ∀ j, A j ≠ 0 → m0 ≤ j ∧ j ≤ m0 + d)
    (N : ℤ) (hN : lmul (single i c) A N ≠ 0) : i + m0 ≤ N ∧ N ≤ i + m0 + d := by
  rw [lmul_single_left] at hN
  have := hA _ (right_ne_zero_of_mul hN); omega

/-- Lemma lem:window, existence: every `B` is congruent modulo `D_a(A·ℂ[t^{±1}])` to an element
of `ℂ[t^{±1}]_J`. -/
theorem window_exists (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B : ℤ →₀ ℂ) : ∃ k, InJ j0 d (B - DL a (lmul k A)) := by
  obtain ⟨hA0, hAd, hAs⟩ := hA
  -- induction on the size of the support interval around `J`
  have main : ∀ n : ℕ, ∀ B : ℤ →₀ ℂ, (∀ j, B j ≠ 0 → j0 - n ≤ j ∧ j ≤ j0 + d - 1 + n) →
      ∃ k, InJ j0 d (B - DL a (lmul k A)) := by
    intro n
    induction n with
    | zero =>
      intro B hB; refine ⟨0, fun j hj => ?_⟩
      have hj' : B j ≠ 0 := by simpa [lmul_zero_left] using hj
      have := hB j hj'; push_cast at this; omega
    | succ n ih =>
      intro B hB
      set p : ℤ := j0 - n - 1
      set q : ℤ := j0 + d + n
      have hp : (p:ℂ) + a ≠ 0 := by intro h; have := hJ p h; omega
      have hq : (q:ℂ) + a ≠ 0 := by intro h; have := hJ q h; omega
      set k' : ℤ →₀ ℂ := single (q - m0 - d) (B q / (((q:ℂ) + a) * A (m0 + d))) +
        single (p - m0) (B p / (((p:ℂ) + a) * A m0))
      set B' := B - DL a (lmul k' A)
      have e : ∀ N, B' N = B N - ((N:ℂ) + a) * (B q / (((q:ℂ) + a) * A (m0 + d)) * A (N - (q - m0 - d))
          + B p / (((p:ℂ) + a) * A m0) * A (N - (p - m0))) := by
        intro N
        simp only [B', k', Finsupp.sub_apply, DL_apply, lmul_add_left, Finsupp.add_apply, lmul_single_left]
      have hB' : ∀ j, B' j ≠ 0 → j0 - n ≤ j ∧ j ≤ j0 + d - 1 + n := by
        intro j hj
        rw [e] at hj
        by_contra hc
        apply hj
        have zA : ∀ M, (M < m0 ∨ m0 + d < M) → A M = 0 := by
          intro M hM; by_contra h'; have := hAs M h'; omega
        rcases (show j < p ∨ j = p ∨ j = q ∨ q < j by omega) with h | h | h | h
        · have : B j = 0 := by by_contra h'; have := hB j h'; omega
          rw [this, zA (j - (q - m0 - d)) (by omega), zA (j - (p - m0)) (by omega)]; ring
        · subst h
          rw [zA (p - (q - m0 - d)) (by omega), show p - (p - m0) = m0 by ring]
          field_simp; ring
        · subst h
          rw [zA (q - (p - m0)) (by omega), show q - (q - m0 - d) = m0 + d by ring]
          field_simp; ring
        · have : B j = 0 := by by_contra h'; have := hB j h'; omega
          rw [this, zA (j - (q - m0 - d)) (by omega), zA (j - (p - m0)) (by omega)]; ring
      obtain ⟨k'', hk''⟩ := ih B' hB'
      refine ⟨k' + k'', ?_⟩
      have : B - DL a (lmul (k' + k'') A) = B' - DL a (lmul k'' A) := by
        simp only [B', lmul_add_left, map_add]; abel
      rw [this]; exact hk''
  -- every `B` has bounded support
  by_cases hB0 : B = 0
  · exact ⟨0, by intro j hj; simp [hB0, lmul_zero_left] at hj⟩
  obtain ⟨-, hT⟩ := dtop_spec B hB0
  obtain ⟨-, hBo⟩ := dbot_spec B hB0
  refine main ((max (j0 - dbot B) (dtop B - (j0 + d - 1))).toNat) B ?_
  intro j hj
  have := hT j hj; have := hBo j hj
  constructor <;> omega

/-- Lemma lem:window: `ℂ[t^{±1}] = ℂ[t^{±1}]_J ⊕ D_a(A·ℂ[t^{±1}])`; for every `B` there is a unique
`k` with `B - D_a(kA) ∈ ℂ[t^{±1}]_J`. -/
theorem lem_window (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B : ℤ →₀ ℂ) : ∃! k, InJ j0 d (B - DL a (lmul k A)) := by
  obtain ⟨k, hk⟩ := window_exists a A m0 d j0 hA hd hJ B
  refine ⟨k, hk, fun k' hk' => ?_⟩
  have := inJ_sub hk hk'
  have e : B - DL a (lmul k A) - (B - DL a (lmul k' A)) = DL a (lmul (k' - k) A) := by
    rw [lmul_sub_left, map_sub]; abel
  rw [e] at this
  exact sub_eq_zero.1 (window_unique a A m0 d j0 hA hd hJ _ this)

/-- negative control for admissibility (remark after Lemma lem:window): for `A = 1 + t` and
`J = {1-a}` (`a ∈ ℤ`, so `-a ∉ J`) one has `D_a(t^{-a}A) = t^{1-a} ∈ ℂ[t^{±1}]_J`. -/
theorem window_needs_admissible (A0 : ℤ) :
    DL (A0:ℂ) (lmul (single (-A0) 1) (single 0 1 + single 1 1)) = single (1 - A0) 1 := by
  rw [lmul_add_right, lmul_single_single, lmul_single_single, map_add, DL_single, DL_single]
  ext N; simp only [Finsupp.add_apply, single_apply]
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring1) | simp_all

end Wab
