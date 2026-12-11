/-
  PART 5, §2: Theorem thm:LieQAut, necessity — step (2): the Witt part.
  `(𝖠,F)` induces a quasi-automorphism `(𝖠̄,F̄)` of the Witt algebra, and Proposition prop:WittQAut
  gives `F(L_n) ≡ λεγ^nL_{εn+k}`, `𝖠(L_n) ≡ λ²εγ^nL_{εn+2k}` (mod `I`).
  In the exceptional case `b = 1`, `a ∈ ℤ` the map `𝖠` need not preserve `I`; the injectivity of
  `𝖠̄` is obtained from `ε_a([x,y]) = 0`.
-/
import WabLean.P5Step1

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

lemma eta_sum (Q : ℤ →₀ ℂ) : eta Q = ∑ j ∈ Q.support, Q j • I j := by
  conv_lhs => rw [← Finsupp.sum_single Q]
  rw [Finsupp.sum, map_sum]; simp [I, smul_single]

lemma wpL_I (m : ℤ) : wpL (I m) = 0 := by rw [show I m = eta (single m 1) by simp [I], wpL_eta]

/-- `F(I) ⊆ I` for all of `I` -/
theorem F_eta (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (Q : ℤ →₀ ℂ) : wpL (F (eta Q)) = 0 := by
  rw [eta_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero; intro j _
  rw [map_smul, map_smul, F_I a b HQ A F h j, smul_zero]

/-- `[x, Qη] ∈ I` and it only depends on the Witt part of `x`. -/
lemma br_x_eta (a b : ℂ) (x : W) (Q : ℤ →₀ ℂ) : br a b x (eta Q) = br a b (witt (wpL x)) (eta Q) := by
  conv_lhs => rw [decompL x]
  rw [map_add, LinearMap.add_apply, br_II, add_zero]

/-- `𝖠⁻¹(I_m) ∈ I` (for `b ≠ 1`, or `m + a ≠ 0`). -/
theorem Ainv_I (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (m : ℤ) (hm : b ≠ 1 ∨ (m:ℂ) + a ≠ 0) :
    wpL (A.symm (I m)) = 0 := by
  have h' := qaut_symm a b A F h
  -- `I_m` is a multiple of `[L_n, I_{m-n}]`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ((m - n : ℤ) : ℂ) + a + b * n ≠ 0 := by
    by_cases h0 : (m:ℂ) + a = 0
    · refine ⟨1, ?_⟩
      have hb : b ≠ 1 := hm.resolve_right (not_not.2 h0)
      push_cast; intro h1; apply hb; linear_combination h1 - h0
    · exact ⟨0, by push_cast; simpa using h0⟩
  have e : br a b (L n) (I (m - n)) = (-(((m - n : ℤ) : ℂ) + a + b * n)) • I m := by
    simp [L, I, brB, smul_single] <;> ring_nf
  have hIm : I m = (-(((m - n : ℤ) : ℂ) + a + b * n))⁻¹ • br a b (L n) (I (m - n)) := by
    rw [e, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hn), one_smul]
  rw [hIm, map_smul, map_smul, h']
  have : F.symm (I (m - n)) = eta (ipL (F.symm (I (m - n)))) := by
    conv_lhs => rw [decompL (F.symm (I (m - n)))]
    rw [F_I a b HQ A.symm F.symm h' (m - n), map_zero, zero_add]
  rw [this, (inI_iff _).1 (by rw [br_x_eta]; exact DI_br_wI a b _ _), smul_zero]

/-- the induced maps on the Witt algebra -/
noncomputable def barM (T : W →ₗ[ℂ] W) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := wpL ∘ₗ T ∘ₗ witt

lemma barM_apply (T : W →ₗ[ℂ] W) (P : ℤ →₀ ℂ) : barM T P = wpL (T (witt P)) := rfl

/-- `ε_a(𝖠(witt P)) = 0` in the exceptional case (`b = 1`, `a = A0 ∈ ℤ`): `witt P ∈ [W,W]`. -/
lemma epsA_A_witt (A0 : ℤ) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br (A0:ℂ) 1 x y) = br (A0:ℂ) 1 (F x) (F y)) (P : ℤ →₀ ℂ) :
    (A (witt P)) (true, -A0) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single n c =>
    have e : single n c = c • single n (1:ℂ) := by simp
    rw [e, map_smul, map_smul, Finsupp.smul_apply]
    by_cases hn : n = 0
    · subst hn
      have hw : witt (single 0 (1:ℂ)) = (2:ℂ)⁻¹ • br (A0:ℂ) 1 (L 1) (L (-1)) := by
        simp [L, brB, smul_single]; rw [← Finsupp.single_add]; norm_num
      rw [hw, map_smul, h, Finsupp.smul_apply]
      have := epsA_br A0 (F (L 1)) (F (L (-1))); simp only [epsA] at this; rw [this]; simp
    · have hw : witt (single n (1:ℂ)) = (n:ℂ)⁻¹ • br (A0:ℂ) 1 (L n) (L 0) := by
        have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
        simp [L, brB, smul_single, inv_mul_cancel₀ hn']
      rw [hw, map_smul, h, Finsupp.smul_apply]
      have := epsA_br A0 (F (L n)) (F (L 0)); simp only [epsA] at this; rw [this]; simp

/-- Step (2): `(𝖠̄, F̄)` is a quasi-automorphism of the Witt algebra with `F̄`, `𝖠̄` bijective. -/
theorem bar_qaut (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) :
    (∀ P Q, barM A (wb P Q) = wb (barM F P) (barM F Q)) ∧ Function.Bijective (barM F) ∧
      Function.Bijective (barM A) := by
  have h' := qaut_symm a b A F h
  have hom : ∀ P Q, barM A (wb P Q) = wb (barM F P) (barM F Q) := by
    intro P Q; simp only [barM_apply, LinearEquiv.coe_coe]; rw [← br_witt_witt a b, h, wpL_br]
  -- `F̄` bijective
  have Fbij : Function.Bijective (barM F) := by
    constructor
    · intro P P' hPP'
      simp only [barM_apply, LinearEquiv.coe_coe] at hPP'
      have hz : wpL (F (witt (P - P'))) = 0 := by rw [map_sub, map_sub, map_sub, hPP', sub_self]
      have : F (witt (P - P')) = eta (ipL (F (witt (P - P')))) := by
        conv_lhs => rw [decompL (F (witt (P - P')))]
        rw [hz, map_zero, zero_add]
      have h2 := congrArg (fun z => wpL (F.symm z)) this
      simp only [LinearEquiv.symm_apply_apply, wpL_witt] at h2
      rw [F_eta a b HQ A.symm F.symm h'] at h2
      exact sub_eq_zero.1 h2
    · intro Q
      refine ⟨wpL (F.symm (witt Q)), ?_⟩
      simp only [barM_apply, LinearEquiv.coe_coe]
      have e : witt (wpL (F.symm (witt Q))) = F.symm (witt Q) - eta (ipL (F.symm (witt Q))) := by
        rw [eq_sub_iff_add_eq]; exact (decompL _).symm
      rw [e, map_sub, LinearEquiv.apply_symm_apply, map_sub, wpL_witt, F_eta a b HQ A F h, sub_zero]
  refine ⟨hom, Fbij, ?_, ?_⟩
  · -- `𝖠̄` injective
    intro P P' hPP'
    simp only [barM_apply, LinearEquiv.coe_coe] at hPP'
    set z := A (witt (P - P'))
    have hz : wpL z = 0 := by simp only [z]; rw [map_sub, map_sub, map_sub, hPP', sub_self]
    have hzI : z = eta (ipL z) := by conv_lhs => rw [decompL z]; rw [hz, map_zero, zero_add]
    -- every `m` in the support of `ipL z` is admissible for `Ainv_I`
    have hadm : ∀ m ∈ (ipL z).support, b ≠ 1 ∨ (m:ℂ) + a ≠ 0 := by
      intro m hm
      by_cases hb : b = 1
      · right; intro h0
        subst hb
        have ha : a = ((-m : ℤ) : ℂ) := by push_cast; linear_combination h0
        subst ha
        have := epsA_A_witt (-m) A F h (P - P')
        rw [neg_neg] at this
        apply Finsupp.mem_support_iff.1 hm
        rw [ipL_apply]; exact this
      · left; exact hb
    have hw : witt (P - P') = A.symm (eta (ipL z)) := by rw [← hzI]; simp [z]
    have := congrArg wpL hw
    rw [wpL_witt, eta_sum, map_sum, map_sum] at this
    rw [Finset.sum_eq_zero (fun m hm => by
      rw [map_smul, map_smul, Ainv_I a b HQ A F h m (hadm m hm), smul_zero])] at this
    exact sub_eq_zero.1 this
  · -- `𝖠̄` surjective: the Witt algebra is perfect
    have hsing : ∀ n : ℤ, ∃ P, barM A P = single n 1 := by
      intro n
      obtain ⟨X, hX⟩ := Fbij.2 (single n 1)
      by_cases hn : n = 0
      · subst hn
        obtain ⟨X1, hX1⟩ := Fbij.2 (single 1 1)
        obtain ⟨X2, hX2⟩ := Fbij.2 (single (-1) 1)
        refine ⟨(2:ℂ)⁻¹ • wb X1 X2, ?_⟩
        rw [map_smul, hom, hX1, hX2, wb_single, smul_single]; norm_num
      · obtain ⟨X0, hX0⟩ := Fbij.2 (single 0 1)
        refine ⟨(n:ℂ)⁻¹ • wb X X0, ?_⟩
        have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
        rw [map_smul, hom, hX, hX0, wb_single]; simp [smul_single, inv_mul_cancel₀ hn']
    intro Y
    induction Y using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add f g hf hg =>
      obtain ⟨P1, h1⟩ := hf; obtain ⟨P2, h2⟩ := hg; exact ⟨P1 + P2, by rw [map_add, h1, h2]⟩
    | single n c =>
      obtain ⟨P, hP⟩ := hsing n
      exact ⟨c • P, by rw [map_smul, hP, smul_single, smul_eq_mul, mul_one]⟩

/-- Step (2): the Witt parts of `F` and `𝖠` (via Proposition prop:WittQAut). -/
theorem witt_part (a b : ℂ) (HQ : HQDerG a b) (HW : HWittQDer) (HAW : HAutWitt) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) :
    ∃ (lam γ : ℂ) (k ε : ℤ), lam ≠ 0 ∧ γ ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ ∀ n : ℤ,
      wpL (F (L n)) = single (ε * n + k) (lam * ε * γ ^ n) ∧
      wpL (A (L n)) = single (ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n) := by
  obtain ⟨hom, Fbij, Abij⟩ := bar_qaut a b HQ A F h
  set Fb := LinearEquiv.ofBijective (barM F) Fbij
  set Ab := LinearEquiv.ofBijective (barM A) Abij
  obtain ⟨lam, γ, k, ε, hl, hγ, hε, hn⟩ := wittQAut_nec HW HAW Ab Fb (fun P Q => hom P Q)
  refine ⟨lam, γ, k, ε, hl, hγ, hε, fun n => ⟨?_, ?_⟩⟩
  · have := (hn n).1; simp only [Fb, LinearEquiv.ofBijective_apply, barM_apply] at this
    rw [show L n = witt (single n 1) by simp [L]]; exact this
  · have := (hn n).2; simp only [Ab, LinearEquiv.ofBijective_apply, barM_apply] at this
    rw [show L n = witt (single n 1) by simp [L]]; exact this

end Wab
