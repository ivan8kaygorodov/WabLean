/-
  PART 5, §2: framework for Theorem thm:LieQAut.
  * monomial maps `L_n ↦ c_n L_{εn+k}`, `I_m ↦ d_m I_{εm+e}` (all twists are of this form),
    their bijectivity and a criterion for a pair of them to be a quasi-automorphism;
  * step (4) of the proof ("the unipotent part") in abstract form.
-/
import WabLean.P5Step2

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

/-- monomial map `L_n ↦ c_n L_{εn+k}`, `I_m ↦ d_m I_{εm+e}` -/
noncomputable def Mon (cL dI : ℤ → ℂ) (ε k e : ℤ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, ε * n + k) (cL n)
  | (true, m) => single (true, ε * m + e) (dI m)

lemma Mon_L (cL dI : ℤ → ℂ) (ε k e n : ℤ) : Mon cL dI ε k e (L n) = single (false, ε * n + k) (cL n) := by
  simp [Mon, L]
lemma Mon_I (cL dI : ℤ → ℂ) (ε k e m : ℤ) : Mon cL dI ε k e (I m) = single (true, ε * m + e) (dI m) := by
  simp [Mon, I]

lemma Mon_comp (cL dI cL' dI' : ℤ → ℂ) (ε k e k' e' : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hc : ∀ n, cL n * cL' (ε * n + k) = 1) (hd : ∀ m, dI m * dI' (ε * m + e) = 1)
    (hk : ε * k + k' = 0) (he : ε * e + e' = 0) (x : W) :
    Mon cL' dI' ε k' e' (Mon cL dI ε k e x) = x := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single i c =>
    obtain ⟨_|_, n⟩ := i
    · simp only [Mon, ofB_single, map_smul]
      rw [smul_single, smul_single, show ε * (ε * n + k) + k' = n by linear_combination n * hε2 + hk,
        smul_eq_mul, smul_eq_mul, hc, mul_one]
    · simp only [Mon, ofB_single, map_smul]
      rw [smul_single, smul_single, show ε * (ε * n + e) + e' = n by linear_combination n * hε2 + he,
        smul_eq_mul, smul_eq_mul, hd, mul_one]

/-- a monomial map with non-zero coefficients is bijective -/
theorem Mon_bij (cL dI : ℤ → ℂ) (ε k e : ℤ) (hε : ε = 1 ∨ ε = -1) (hc : ∀ n, cL n ≠ 0)
    (hd : ∀ m, dI m ≠ 0) : Function.Bijective (Mon cL dI ε k e) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set cL' : ℤ → ℂ := fun n' => (cL (ε * (n' - k)))⁻¹
  set dI' : ℤ → ℂ := fun m' => (dI (ε * (m' - e)))⁻¹
  have l : ∀ x, Mon cL' dI' ε (-(ε * k)) (-(ε * e)) (Mon cL dI ε k e x) = x := by
    apply Mon_comp _ _ _ _ ε k e _ _ hε
    · intro n; simp only [cL']
      rw [show ε * (ε * n + k - k) = n by linear_combination n * hε2]; exact mul_inv_cancel₀ (hc n)
    · intro m; simp only [dI']
      rw [show ε * (ε * m + e - e) = m by linear_combination m * hε2]; exact mul_inv_cancel₀ (hd m)
    · ring
    · ring
  have r : ∀ x, Mon cL dI ε k e (Mon cL' dI' ε (-(ε * k)) (-(ε * e)) x) = x := by
    apply Mon_comp _ _ _ _ ε _ _ k e hε
    · intro n; simp only [cL']
      rw [show ε * n + -(ε * k) = ε * (n - k) by ring]; exact inv_mul_cancel₀ (hc _)
    · intro m; simp only [dI']
      rw [show ε * m + -(ε * e) = ε * (m - e) by ring]; exact inv_mul_cancel₀ (hd _)
    · linear_combination (-k) * hε2
    · linear_combination (-e) * hε2
  exact ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩

lemma single_congr' {i i' : Idx} {v v' : ℂ} (h1 : i = i') (h2 : v = v') : single i v = single i' v' := by
  rw [h1, h2]

/-- a pair of monomial maps is a quasi-automorphism of `W(a,b)` as soon as the relations on
`[L_n,L_m]` and `[L_n,I_m]` hold. -/
theorem Mon_qaut (a b : ℂ) (cL dI cL' dI' : ℤ → ℂ) (ε k e : ℤ)
    (hLL : ∀ n m : ℤ, ((n:ℂ) - m) * cL' (n + m) = cL n * cL m * ((ε:ℂ) * ((n:ℂ) - m)))
    (hLI : ∀ n m : ℤ, (-((m:ℂ) + a + b * n)) * dI' (n + m) =
      cL n * dI m * (-((((ε * m + e : ℤ)) : ℂ) + a + b * (((ε * n + k : ℤ)) : ℂ)))) :
    IsQAut a b (Mon cL' dI' ε (2 * k) (k + e)) (Mon cL dI ε k e) := by
  apply isQAut_of_basis
  rintro ⟨_|_, n⟩ ⟨_|_, m⟩
  · simp only [brB, Mon, ofB_single, one_smul, br_single]
    rw [smul_single, smul_single, smul_eq_mul, smul_eq_mul]
    apply single_congr'
    · congr 1; ring
    · push_cast; linear_combination hLL n m
  · simp only [brB, Mon, ofB_single, one_smul, br_single]
    rw [smul_single, smul_single, smul_eq_mul, smul_eq_mul]
    apply single_congr'
    · congr 1; ring
    · linear_combination hLI n m
  · simp only [brB, Mon, ofB_single, one_smul, br_single]
    rw [smul_single, smul_single, smul_eq_mul, smul_eq_mul]
    apply single_congr'
    · congr 1; ring
    · have := hLI m n
      rw [add_comm m n] at this
      linear_combination -this
  · simp [brB, Mon]

lemma Mon_eta (cL dI : ℤ → ℂ) (ε k e : ℤ) (Q : ℤ →₀ ℂ) : wpL (Mon cL dI ε k e (eta Q)) = 0 := by
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single j c => simp [Mon]; rw [show single (true, ε * j + e) (c * dI j) = eta (single (ε * j + e) (c * dI j)) by simp, wpL_eta]

lemma Mon_witt (cL dI : ℤ → ℂ) (ε k e : ℤ) (P : ℤ →₀ ℂ) : ipL (Mon cL dI ε k e (witt P)) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single j c => simp [Mon]; rw [show single (false, ε * j + k) (c * cL j) = witt (single (ε * j + k) (c * cL j)) by simp, ipL_witt]

/-! ### Step (4): the unipotent part (abstract form) -/

/-- Step (4) of the proof of Theorem thm:LieQAut: if `F` agrees with the twist `Θ` on `I` up to
`Φ` and has the same Witt parts, and similarly `𝖠` and `Θ'` up to `Φ'` (with `Φ` central and
`Φ'` vanishing on brackets), then `F = (id+N)Θ + Φ`, `𝖠 = (id+N')Θ' + Φ'` with `(N',N) ∈ 𝒰`. -/
theorem unipotent (a b : ℂ) (A F : W →ₗ[ℂ] W) (h : ∀ x y, A (br a b x y) = br a b (F x) (F y))
    (Θ Θ' : W ≃ₗ[ℂ] W) (hΘ : ∀ x y, Θ' (br a b x y) = br a b (Θ x) (Θ y))
    (hΘI : ∀ Q, wpL (Θ.symm (eta Q)) = 0) (hΘI' : ∀ Q, wpL (Θ'.symm (eta Q)) = 0)
    (Φ Φ' : W →ₗ[ℂ] W) (hΦ : ∀ x y, br a b (Φ x) y = 0) (hΦ' : ∀ x y, Φ' (br a b x y) = 0)
    (hFw : ∀ x, wpL (F x - Φ x - Θ x) = 0) (hFI : ∀ Q, F (eta Q) - Φ (eta Q) - Θ (eta Q) = 0)
    (hAw : ∀ x, wpL (A x - Φ' x - Θ' x) = 0) (hAI : ∀ Q, A (eta Q) - Φ' (eta Q) - Θ' (eta Q) = 0) :
    ∃ N N' : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧
      (∀ x, wpL (N' x) = 0) ∧ (∀ Q, N' (eta Q) = 0) ∧ IsQDer a b N' N ∧
      (∀ x, F x = Θ x + N (Θ x) + Φ x) ∧ (∀ x, A x = Θ' x + N' (Θ' x) + Φ' x) := by
  set N : W →ₗ[ℂ] W := (F - Φ - Θ.toLinearMap) ∘ₗ Θ.symm.toLinearMap
  set N' : W →ₗ[ℂ] W := (A - Φ' - Θ'.toLinearMap) ∘ₗ Θ'.symm.toLinearMap
  have hNΘ : ∀ x, N (Θ x) = F x - Φ x - Θ x := by intro x; simp [N]
  have hNΘ' : ∀ x, N' (Θ' x) = A x - Φ' x - Θ' x := by intro x; simp [N']
  have etaR : ∀ (T : W ≃ₗ[ℂ] W), (∀ Q, wpL (T.symm (eta Q)) = 0) → ∀ Q, T.symm (eta Q) = eta (ipL (T.symm (eta Q))) := by
    intro T hT Q; conv_lhs => rw [decompL (T.symm (eta Q))]
    rw [hT, map_zero, zero_add]
  have p1 : ∀ x, wpL (N x) = 0 := by
    intro x; simp only [N, LinearMap.comp_apply, LinearEquiv.coe_coe]
    simpa using hFw (Θ.symm x)
  have p2 : ∀ Q, N (eta Q) = 0 := by
    intro Q; simp only [N, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [etaR Θ hΘI Q]; simpa using hFI _
  have p3 : ∀ x, wpL (N' x) = 0 := by
    intro x; simp only [N', LinearMap.comp_apply, LinearEquiv.coe_coe]
    simpa using hAw (Θ'.symm x)
  have p4 : ∀ Q, N' (eta Q) = 0 := by
    intro Q; simp only [N', LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [etaR Θ' hΘI' Q]; simpa using hAI _
  clear_value N N'
  refine ⟨N, N', p1, p2, p3, p4, ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨x, rfl⟩ := Θ.surjective u
    obtain ⟨y, rfl⟩ := Θ.surjective v
    rw [← hΘ, hNΘ', hNΘ, hNΘ, hΦ', h]
    have hI : ∀ z, wpL (F z - Φ z - Θ z) = 0 := hFw
    have e1 : F x = Θ x + (F x - Φ x - Θ x) + Φ x := by abel
    have e2 : F y = Θ y + (F y - Φ y - Θ y) + Φ y := by abel
    have hII : br a b (F x - Φ x - Θ x) (F y - Φ y - Θ y) = 0 := by
      rw [decompL (F x - Φ x - Θ x), decompL (F y - Φ y - Θ y), hI x, hI y]
      simp [br_II]
    have hΦr : ∀ z w, br a b z (Φ w) = 0 := fun z w => by rw [br_antisymm, hΦ, neg_zero]
    conv_lhs => rw [e1, e2]
    simp only [map_add, LinearMap.add_apply, hΦ, hΦr, hII, add_zero]
    rw [hΘ]
    generalize br a b (Θ x) (Θ y) = T1
    generalize br a b (Θ x) (F y - Φ y - Θ y) = T2
    generalize br a b (F x - Φ x - Θ x) (Θ y) = T3
    abel
  · intro x; rw [hNΘ, add_sub_cancel, sub_add_cancel]
  · intro x; rw [hNΘ', add_sub_cancel, sub_add_cancel]

end Wab
