/-
  PART 5, §2: Theorem thm:LieQAut, necessity, assembled — case `b ∉ {0,1}` (twist (T1)).
-/
import WabLean.P5Step3a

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

/-- a bijective monomial map maps `I` onto `I` -/
lemma Mon_symm_eta (cL dI : ℤ → ℂ) (ε k e : ℤ) (hb : Function.Bijective (Mon cL dI ε k e))
    (Q : ℤ →₀ ℂ) : wpL ((LinearEquiv.ofBijective _ hb).symm (eta Q)) = 0 := by
  set Θ := LinearEquiv.ofBijective _ hb
  set z := Θ.symm (eta Q)
  have hz : Θ z = eta Q := by simp [z]
  have e1 : Θ (witt (wpL z)) = witt (wpL (Θ (witt (wpL z)))) := by
    conv_lhs => rw [decompL (Θ (witt (wpL z)))]
    simp only [Θ, LinearEquiv.ofBijective_apply, Mon_witt, map_zero, add_zero]
  have e2 : wpL (Θ (witt (wpL z))) = 0 := by
    have := congrArg wpL hz
    rw [decompL z, map_add, map_add, wpL_eta] at this
    simp only [Θ, LinearEquiv.ofBijective_apply, Mon_eta, add_zero] at this
    simpa [Θ] using this
  have : Θ (witt (wpL z)) = Θ 0 := by rw [e1, e2, map_zero, map_zero]
  have := congrArg wpL (Θ.injective this)
  simpa using this

lemma T1_eq_Mon (lam γ μ : ℂ) (ε k r : ℤ) :
    T1 lam γ μ ε k r = Mon (fun n => lam * ε * γ ^ n) (fun m => lam * μ * γ ^ m) ε k r := by
  apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [T1, Mon]

lemma T1'_eq_Mon (lam γ μ : ℂ) (ε k r : ℤ) :
    T1' lam γ μ ε k r = Mon (fun n => lam ^ 2 * ε * γ ^ n) (fun m => lam ^ 2 * μ * γ ^ m) ε (2 * k) (k + r) := by
  apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [T1', Mon] <;> ring_nf

/-- agreement on the Witt parts, extended from the basis -/
lemma wpL_agree (T S : W →ₗ[ℂ] W) (hTI : ∀ Q, wpL (T (eta Q)) = 0) (hSI : ∀ Q, wpL (S (eta Q)) = 0)
    (hL : ∀ n, wpL (T (L n)) = wpL (S (L n))) : ∀ x, wpL (T x - 0 - S x) = 0 := by
  intro x
  rw [decompL x]
  simp only [map_add, map_sub, sub_zero, hTI, hSI, add_zero]
  induction (wpL x) using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add] at hf hg ⊢; rw [add_sub_add_comm, hf, hg, add_zero]
  | single n c =>
    have : witt (single n c) = c • L n := by simp [L]
    rw [this, map_smul, map_smul, map_smul, map_smul, hL, sub_self]

lemma agree_I (T S : W →ₗ[ℂ] W) (h : ∀ m, T (I m) = S (I m)) : ∀ Q, T (eta Q) - 0 - S (eta Q) = 0 := by
  intro Q
  rw [eta_sum, map_sum, map_sum, sub_zero, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro j _; rw [map_smul, map_smul, h, sub_self]

/-- Theorem thm:LieQAut, necessity, case `b ∉ {0,1}`: every quasi-automorphism `(𝖠,F)` of `W(a,b)`
is `F = (id+N)Θ`, `𝖠 = (id+N')Θ'` with `(Θ',Θ)` a twist of type (T1) (`r = s - bk`) and
`(N',N) ∈ 𝒰` (`N`, `N'` map `W` into `I`, vanish on `I`, and `(N',N)` is a quasi-derivation). -/
theorem lieQAut_nec_T1 (a b : ℂ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (HQ : HQDerG a b) (HW : HWittQDer)
    (HAW : HAutWitt) (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) :
    ∃ (lam γ μ : ℂ) (k r ε : ℤ), lam ≠ 0 ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      (r:ℂ) + b * k + a = ε * a ∧
      ∃ N N' : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧
        (∀ x, wpL (N' x) = 0) ∧ (∀ Q, N' (eta Q) = 0) ∧ IsQDer a b N' N ∧
        (∀ x, F x = T1 lam γ μ ε k r x + N (T1 lam γ μ ε k r x)) ∧
        (∀ x, A x = T1' lam γ μ ε k r x + N' (T1' lam γ μ ε k r x)) := by
  obtain ⟨lam, γ, k, ε, hl, hγ, hε, hw⟩ := witt_part a b HQ HW HAW A F h
  obtain ⟨μ, r, hμ, hr, hFI, hAI⟩ := step3_T1 a b hb0 hb1 HQ A F h lam γ k ε hl hγ hε (fun n => (hw n).1)
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set cL : ℤ → ℂ := fun n => lam * ε * γ ^ n
  set dI : ℤ → ℂ := fun m => lam * μ * γ ^ m
  set cL' : ℤ → ℂ := fun n => lam ^ 2 * ε * γ ^ n
  set dI' : ℤ → ℂ := fun m => lam ^ 2 * μ * γ ^ m
  have hb : Function.Bijective (Mon cL dI ε k r) :=
    Mon_bij _ _ ε k r hε (fun n => by simp only [cL]; exact mul_ne_zero (mul_ne_zero hl hεne) (zpow_ne_zero _ hγ))
      (fun m => by simp only [dI]; exact mul_ne_zero (mul_ne_zero hl hμ) (zpow_ne_zero _ hγ))
  have hb' : Function.Bijective (Mon cL' dI' ε (2 * k) (k + r)) :=
    Mon_bij _ _ ε _ _ hε (fun n => by simp only [cL']; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl) hεne) (zpow_ne_zero _ hγ))
      (fun m => by simp only [dI']; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl) hμ) (zpow_ne_zero _ hγ))
  set Θ := LinearEquiv.ofBijective _ hb
  set Θ' := LinearEquiv.ofBijective _ hb'
  have hΘ : ∀ x y, Θ' (br a b x y) = br a b (Θ x) (Θ y) := by
    have := Mon_qaut a b cL dI cL' dI' ε k r
      (fun n m => by simp only [cL, cL']; rw [zpow_add₀ hγ]; linear_combination (-(lam ^ 2 * γ ^ n * γ ^ m * ((n:ℂ) - m) * ε)) * hεC)
      (fun n m => by
        simp only [cL, dI, dI']; rw [zpow_add₀ hγ]; push_cast
        linear_combination (lam ^ 2 * μ * γ ^ n * γ ^ m) * ((m:ℂ) + a + b * n) * hεC
          + (lam ^ 2 * μ * γ ^ n * γ ^ m * ε) * hr)
    intro x y; exact this x y
  have hAeta : ∀ Q, wpL (A (eta Q)) = 0 := by
    intro Q
    rw [eta_sum, map_sum, map_sum]
    apply Finset.sum_eq_zero; intro j _
    rw [map_smul, map_smul, hAI j, show single (true, ε * j + (k + r)) (lam ^ 2 * μ * γ ^ j) = eta (single (ε * j + (k + r)) (lam ^ 2 * μ * γ ^ j)) by simp, wpL_eta, smul_zero]
  obtain ⟨N, N', p1, p2, p3, p4, hq, hF, hA⟩ := unipotent a b A F h Θ Θ' hΘ
    (Mon_symm_eta _ _ _ _ _ hb) (Mon_symm_eta _ _ _ _ _ hb') 0 0 (by simp) (by simp)
    (wpL_agree _ _ (F_eta a b HQ A F h) (fun Q => by simp [Θ, Mon_eta])
      (fun n => by simp [Θ, Mon_L, cL, (hw n).1]; rw [show single (false, ε * n + k) (lam * ε * γ ^ n) = witt (single (ε * n + k) (lam * ε * γ ^ n)) by simp, wpL_witt]))
    (agree_I _ _ (fun m => by simp [Θ, Mon_I, dI, hFI m]))
    (wpL_agree _ _ hAeta (fun Q => by simp [Θ', Mon_eta])
      (fun n => by simp [Θ', Mon_L, cL', (hw n).2]; rw [show single (false, ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n) = witt (single (ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n)) by simp, wpL_witt]))
    (agree_I _ _ (fun m => by simp [Θ', Mon_I, dI', hAI m]))
  refine ⟨lam, γ, μ, k, r, ε, hl, hγ, hμ, hε, hr, N, N', p1, p2, p3, p4, hq, fun x => ?_, fun x => ?_⟩
  · have := hF x; simp only [LinearEquiv.coe_coe, LinearMap.zero_apply, add_zero] at this
    rw [this, T1_eq_Mon]; simp [Θ, cL, dI]
  · have := hA x; simp only [LinearEquiv.coe_coe, LinearMap.zero_apply, add_zero] at this
    rw [this, T1'_eq_Mon]; simp [Θ', cL', dI']

end Wab
