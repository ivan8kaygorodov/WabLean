/-
  PART 6: Lemma lem:localinner-b, step (1) (reduction to homogeneous maps) and assembly.
-/
import WabLean.P6LocB2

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

/-! ### `𝒪` and `V(P)` are subspaces -/

lemma IsO_zero (a b : ℂ) : IsO a b 0 := Or.inl rfl

lemma IsO_smul (a b c : ℂ) (O : W →ₗ[ℂ] W) (h : IsO a b O) : IsO a b (c • O) := by
  rcases h with rfl | ⟨A0, ha, hb⟩
  · left; simp
  right; refine ⟨A0, ha, ?_⟩
  rcases hb with ⟨hb, α, β, rfl⟩ | ⟨hb, β, rfl⟩ | ⟨hb, β, rfl⟩
  · exact Or.inl ⟨hb, c * α, c * β, by rw [smul_add, smul_smul, smul_smul]⟩
  · exact Or.inr (Or.inl ⟨hb, c * β, by rw [smul_smul]⟩)
  · exact Or.inr (Or.inr ⟨hb, c * β, by rw [smul_smul]⟩)

lemma IsO_add (a b : ℂ) (O O' : W →ₗ[ℂ] W) (h : IsO a b O) (h' : IsO a b O') : IsO a b (O + O') := by
  rcases h with rfl | ⟨A0, ha, hb⟩
  · simpa using h'
  rcases h' with rfl | ⟨A1, ha', hb'⟩
  · rw [add_zero]; exact Or.inr ⟨A0, ha, hb⟩
  have := Int.cast_injective (ha.symm.trans ha'); subst this
  right; refine ⟨A0, ha, ?_⟩
  rcases hb with ⟨rfl, α, β, rfl⟩ | ⟨rfl, β, rfl⟩ | ⟨rfl, β, rfl⟩
  · rcases hb' with ⟨-, α', β', rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl ⟨rfl, α + α', β + β', by rw [add_smul, add_smul]; abel⟩
    · norm_num at h1
    · norm_num at h1
  · rcases hb' with ⟨h1, -⟩ | ⟨-, β', rfl⟩ | ⟨h1, -⟩
    · norm_num at h1
    · exact Or.inr (Or.inl ⟨rfl, β + β', by rw [add_smul]⟩)
    · norm_num at h1
  · rcases hb' with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, β', rfl⟩
    · norm_num at h1
    · norm_num at h1
    · exact Or.inr (Or.inr ⟨rfl, β + β', by rw [add_smul]⟩)

/-- `V(P)` as a submodule -/
noncomputable def VS (a b : ℂ) (P : ℤ →₀ ℂ) : Submodule ℂ (ℤ →₀ ℂ) where
  carrier := {Y | InV a b P Y}
  add_mem' := by
    rintro Y Y' ⟨k, O, hO, rfl⟩ ⟨k', O', hO', rfl⟩
    exact ⟨k + k', O + O', IsO_add a b O O' hO hO', by simp [map_add]; abel⟩
  zero_mem' := ⟨0, 0, IsO_zero a b, by simp⟩
  smul_mem' := by
    rintro c Y ⟨k, O, hO, rfl⟩
    exact ⟨c • k, c • O, IsO_smul a b c O hO, by simp [map_smul, smul_add]⟩

/-! ### Equivariance under `φ_γ` -/

lemma MB_phi' (a b : ℂ) (c : ℂ) (hc : c ≠ 0) (P k : ℤ →₀ ℂ) :
    phiL c (MB a b P k) = MB a b (phiL c P) (phiL c k) := by
  have e : ∀ n i : ℤ, phiL c (MB a b (single n 1) (single i 1)) =
      MB a b (phiL c (single n 1)) (phiL c (single i 1)) := by
    intro n i
    rw [MB_single_single, phiL_single, phiL_single, phiL_single, one_mul, one_mul,
      ← Finsupp.smul_single_one n (c ^ n), ← Finsupp.smul_single_one i (c ^ i),
      map_smul, map_smul, LinearMap.smul_apply, MB_single_single, smul_smul, smul_single, smul_eq_mul,
      zpow_add₀ hc]
    congr 1; ring
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single n x =>
    induction k using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single i y =>
      rw [show single n x = x • single n (1:ℂ) by simp, show single i y = y • single i (1:ℂ) by simp]
      simp only [map_smul, LinearMap.smul_apply, e]

lemma phiL_inv (γ : ℂ) (hγ : γ ≠ 0) (P : ℤ →₀ ℂ) : phiL γ⁻¹ (phiL γ P) = P := by
  ext j; rw [phiL_apply, phiL_apply, ← mul_assoc, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hγ), one_mul]

lemma InV_phi (a b γ : ℂ) (hγ : γ ≠ 0) (P Y : ℤ →₀ ℂ) (h : InV a b (phiL γ P) Y) :
    InV a b P (phiL γ⁻¹ Y) := by
  obtain ⟨k, O, hO, rfl⟩ := h
  rcases hO with rfl | ⟨A0, rfl, hb⟩
  · refine ⟨phiL γ⁻¹ k, 0, IsO_zero _ _, ?_⟩
    simp only [LinearMap.zero_apply, map_zero, add_zero]
    rw [MB_phi' a b γ⁻¹ (inv_ne_zero hγ), phiL_inv γ hγ]
  have hO : IsO (A0:ℂ) b O := Or.inr ⟨A0, rfl, hb⟩
  refine ⟨phiL γ⁻¹ k, γ ^ A0 • O, IsO_smul _ _ _ O hO, ?_⟩
  rw [map_add, MB_phi' (A0:ℂ) b γ⁻¹ (inv_ne_zero hγ), phiL_inv γ hγ]
  congr 1
  ext M
  rw [phiL_apply, ipL_apply, ipL_apply, LinearMap.smul_apply, Finsupp.smul_apply,
    IsO_coef A0 b O hO, IsO_coef A0 b O hO, phiL_apply, smul_eq_mul, zpow_add₀ hγ, inv_zpow]
  field_simp

/-! ### Step (1): the homogeneous components lie in `V(P)` -/

/-- Lemma lem:localinner-b, step (1): if `U(P) ∈ V(P)` for all `P`, then also `U_j(P) ∈ V(P)`. -/
theorem hom_red (a b : ℂ) (U : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (hU : ∀ P, InV a b P (U P)) (j0 : ℤ)
    (P : ℤ →₀ ℂ) : InV a b P (Uj U j0 P) := by
  by_contra hnot
  have hnot' : Uj U j0 P ∉ VS a b P := hnot
  obtain ⟨f, hf, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot' inferInstance
  have hf0 : ∀ y ∈ VS a b P, f y = 0 := by
    intro y hy
    have : f y ∈ (VS a b P).map f := ⟨y, hy, rfl⟩
    rw [hfV] at this; simpa using this
  -- the Laurent polynomial in `γ`
  set w : ℤ → (ℤ →₀ ℂ) := fun n => ∑ N ∈ (U (single n 1)).support,
    single (n - N) (U (single n 1) N * f (single N 1))
  set z : ℤ →₀ ℂ := Finsupp.linearCombination ℂ w P
  have phisum : ∀ (γ : ℂ) (y : ℤ →₀ ℂ), phiL γ y = ∑ N ∈ y.support, single N (y N * γ ^ N) := by
    intro γ y; rw [phi_sum, Finsupp.sum]; apply Finset.sum_congr rfl; intro N _; simp
  have claim1 : ∀ γ : ℂ, γ ≠ 0 → z.sum (fun l x => x * γ ^ l) = f (phiL γ⁻¹ (U (phiL γ P))) := by
    intro γ hγ
    set ev : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun l => γ ^ l)
    have hev : ∀ y : ℤ →₀ ℂ, y.sum (fun l x => x * γ ^ l) = ev y := by
      intro y; simp [ev, Finsupp.linearCombination_apply, smul_eq_mul]
    rw [hev]
    have key : ev ∘ₗ Finsupp.linearCombination ℂ w = f ∘ₗ phiL γ⁻¹ ∘ₗ U ∘ₗ phiL γ := by
      apply Finsupp.lhom_ext; intro n c
      simp only [LinearMap.comp_apply, linearCombination_single, map_smul, phiL_single]
      rw [show single n (c * γ ^ n) = (c * γ ^ n) • single n (1:ℂ) by simp, map_smul, map_smul,
        map_smul, phisum, map_sum, map_sum]
      simp only [w, map_sum, ev, linearCombination_single, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro N _
      rw [show single N (U (single n 1) N * γ⁻¹ ^ N) = (U (single n 1) N * γ⁻¹ ^ N) • single N (1:ℂ) by simp,
        map_smul, smul_eq_mul, inv_zpow, zpow_sub₀ hγ]
      field_simp
    exact congrArg (fun F => F P) key
  have claim2 : z (-j0) = f (Uj U j0 P) := by
    have lin : ∀ Q : ℤ →₀ ℂ, (Finsupp.linearCombination ℂ w Q) (-j0) = f (Uj U j0 Q) := by
      intro Q
      induction Q using Finsupp.induction_linear with
      | zero => simp
      | add f1 g1 hf1 hg1 => rw [map_add, Finsupp.add_apply, hf1, hg1, map_add, map_add]
      | single n c =>
        rw [linearCombination_single, Finsupp.smul_apply,
          show single n c = c • single n (1:ℂ) by simp, map_smul, map_smul, Uj_single, smul_eq_mul]
        simp only [w, Finsupp.finsetSum_apply, single_apply]
        rw [Finset.sum_eq_single (n + j0)]
        · rw [if_pos (by ring), show single (n + j0) (U (single n 1) (n + j0)) =
            (U (single n 1) (n + j0)) • single (n + j0) (1:ℂ) by simp, map_smul]
          simp only [smul_eq_mul]; try ring
        · intro N _ hN; rw [if_neg (by omega)]
        · intro hN; rw [Finsupp.notMem_support_iff.1 hN]; simp
    exact lin P
  have hz : z = 0 := by
    apply laurent_vanish
    intro γ hγ
    rw [claim1 γ hγ]
    apply hf0
    exact InV_phi a b γ hγ P _ (hU (phiL γ P))
  apply hf
  rw [← claim2, hz]; rfl

end Wab
