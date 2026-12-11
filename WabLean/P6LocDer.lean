/-
  PART 6: Theorem thm:LieLocDer for arbitrary `b`: every local derivation of `W(a,b)` is a
  derivation. The cited Theorem thm:LieDer enters as `HDerG`.
-/
import WabLean.P6LocB4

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

/-- Theorem thm:LieDer (cited, [kks26, Prop 20], [tan18]): `Der W(a,b) = ad W ⊕ ℂD_I ⊕ 𝒪`. -/
def HDerG (a b : ℂ) : Prop :=
  ∀ d : W →ₗ[ℂ] W, IsDer a b d → ∃ (p k : ℤ →₀ ℂ) (ν : ℂ) (O : W →ₗ[ℂ] W), IsO a b O ∧
    ∀ x, d x = br a b (witt p + eta k) x + ν • DI x + O x

lemma isDerB_add (a b : ℂ) (d e : W →ₗ[ℂ] W) (hd : IsDer a b d) (he : IsDer a b e) : IsDer a b (d + e) := by
  intro x y; simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, hd x y, he x y]; abel
lemma isDerB_sub (a b : ℂ) (d e : W →ₗ[ℂ] W) (hd : IsDer a b d) (he : IsDer a b e) : IsDer a b (d - e) := by
  intro x y; simp only [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, hd x y, he x y]; abel
lemma isDerB_smul (a b ν : ℂ) (d : W →ₗ[ℂ] W) (hd : IsDer a b d) : IsDer a b (ν • d) := by
  intro x y; simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hd x y, smul_add]

lemma wb_single_gen (l j : ℤ) (y x : ℂ) : wb (single l y) (single j x) = single (l + j) (y * x * ((l:ℂ) - j)) := by
  apply witt_injective; rw [← br_witt_witt 0 0]; simp [brB]
  rw [smul_sub, smul_single, smul_single, smul_eq_mul, smul_eq_mul, ← Finsupp.single_sub]; congr 1; ring

lemma MopB0_wb (P k : ℤ →₀ ℂ) : MopB 0 P k = wb k P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single j x =>
    induction k using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
    | single l y =>
      rw [MopB_single, wb_single_gen]; congr 1; ring

lemma ipL_br_witt_witt (a b : ℂ) (p P : ℤ →₀ ℂ) : ipL (br a b (witt p) (witt P)) = 0 := by
  rw [br_witt_witt, ipL_witt]

/-- the action of a derivation in normal form on `P + Qη` -/
lemma dform_witt (a b ν : ℂ) (p k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (P : ℤ →₀ ℂ) :
    br a b (witt p + eta k) (witt P) + ν • DI (witt P) + O (witt P) =
      witt (wb p P) + eta (MB a b P k + ipL (O (witt P))) := by
  obtain ⟨-, hOw, -, -⟩ := IsO_props a b O hO
  have hOI : O (witt P) = eta (ipL (O (witt P))) := by
    conv_lhs => rw [decompL (O (witt P))]
    rw [hOw, map_zero, zero_add]
  rw [map_add, LinearMap.add_apply, br_witt_witt, br_eta_witt_MB, DI_witt, smul_zero, add_zero, map_add]
  conv_lhs => rw [hOI]
  abel

/-- Theorem thm:LieLocDer (any `b`, given Theorem thm:LieDer as `HDerG`): every local derivation
of the Lie algebra `W(a,b)` is a derivation. -/
theorem lieLocDerB (a b : ℂ) (HD : HDerG a b) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ d : W →ₗ[ℂ] W, IsDer a b d ∧ Δ x = d x) : IsDer a b Δ := by
  -- step (1): the Witt part
  set T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := wpL ∘ₗ Δ ∘ₗ witt
  obtain ⟨p0, hp0⟩ := localinner 0 T (by
    intro P
    obtain ⟨d, hd, hx⟩ := hΔ (witt P)
    obtain ⟨p, k, ν, O, hO, hdf⟩ := HD d hd
    refine ⟨p, ?_⟩
    simp only [T, LinearMap.comp_apply]
    rw [hx, hdf, dform_witt a b ν p k O hO P, map_add, wpL_witt, wpL_eta, add_zero, MopB0_wb])
  set Δ1 := Δ - br a b (witt p0)
  have hΔ1 : ∀ x, ∃ d : W →ₗ[ℂ] W, IsDer a b d ∧ Δ1 x = d x := by
    intro x; obtain ⟨d, hd, hx⟩ := hΔ x
    exact ⟨d - br a b (witt p0), isDerB_sub a b _ _ hd (der_ad a b _), by simp [Δ1, hx]⟩
  have hΔ1w : ∀ P, wpL (Δ1 (witt P)) = 0 := by
    intro P
    have := hp0 P
    simp only [T, LinearMap.comp_apply] at this
    simp only [Δ1, LinearMap.sub_apply, map_sub, this, br_witt_witt, wpL_witt, MopB0_wb, sub_self]
  -- step (2): `U(P) ∈ V(P)`, Lemma lem:localinner-b
  set U : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := ipL ∘ₗ Δ1 ∘ₗ witt
  obtain ⟨k0, O0, hO0, hUN⟩ := localinnerB a b U (by
    intro P
    obtain ⟨d, hd, hx⟩ := hΔ1 (witt P)
    obtain ⟨p, k, ν, O, hO, hdf⟩ := HD d hd
    refine ⟨k, O, hO, ?_⟩
    simp only [U, LinearMap.comp_apply]
    rw [hx, hdf, dform_witt a b ν p k O hO P, map_add, ipL_witt, ipL_eta, zero_add])
  obtain ⟨-, -, hO0d, -⟩ := IsO_props a b O0 hO0
  set N0 : W →ₗ[ℂ] W := br a b (eta k0) + O0
  have hN0 : IsDer a b N0 := isDerB_add a b _ _ (der_ad a b _) hO0d
  set Δ2 := Δ1 - N0
  have hΔ2 : ∀ x, ∃ d : W →ₗ[ℂ] W, IsDer a b d ∧ Δ2 x = d x := by
    intro x; obtain ⟨d, hd, hx⟩ := hΔ1 x
    exact ⟨d - N0, isDerB_sub a b _ _ hd hN0, by simp [Δ2, hx]⟩
  have hΔ2w : ∀ P, Δ2 (witt P) = 0 := by
    intro P
    have h1 : Δ1 (witt P) = eta (U P) := by
      conv_lhs => rw [decompL (Δ1 (witt P))]
      rw [hΔ1w, map_zero, zero_add]; rfl
    simp only [Δ2, N0, LinearMap.sub_apply, LinearMap.add_apply, h1, hUN, sub_self]
  -- step (3): `Δ₂` is a scalar on `I`
  have hΔ2I : ∀ Q, Δ2 (eta Q) = eta (ipL (Δ2 (eta Q))) := by
    intro Q
    obtain ⟨d, hd, hx⟩ := hΔ2 (eta Q)
    obtain ⟨p, k, ν, O, hO, hdf⟩ := HD d hd
    obtain ⟨hOI, -, -, -⟩ := IsO_props a b O hO
    have : wpL (Δ2 (eta Q)) = 0 := by
      rw [hx, hdf]
      simp only [map_add, LinearMap.add_apply, map_smul, br_II, hOI, DI_eta, wpL_eta, smul_zero,
        add_zero, (inI_iff _).1 (DI_br_wI a b p Q)]
    conv_lhs => rw [decompL (Δ2 (eta Q))]
    rw [this, map_zero, zero_add]
  set H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := ipL ∘ₗ Δ2 ∘ₗ eta
  obtain ⟨ν0, hν0⟩ := scalarB a b H (by
    intro Q n M hn hM
    set P := single n (1:ℂ) + single (n + (n * M + 1)) 1
    have hP0 : P ≠ 0 := by
      intro h0; have := congrArg (fun y : ℤ →₀ ℂ => y n) h0
      simp [P, single_apply, show n + (n * M + 1) ≠ n by nlinarith] at this
    obtain ⟨d, hd, hx⟩ := hΔ2 (witt P + eta Q)
    obtain ⟨p, k, ν, O, hO, hdf⟩ := HD d hd
    obtain ⟨hOI, -, -, -⟩ := IsO_props a b O hO
    have hval : Δ2 (witt P + eta Q) = eta (H Q) := by
      rw [map_add, hΔ2w, zero_add]; exact hΔ2I Q
    rw [hx, hdf] at hval
    -- the Witt part: `[p, P] = 0`, hence `p = λP`
    have hOw : ∀ x, wpL (O x) = 0 := (IsO_props a b O hO).2.1
    have hw := congrArg wpL hval
    simp only [map_add, LinearMap.add_apply, map_smul, br_witt_witt, br_eta_witt_MB, br_II, hOI,
      DI_witt, DI_eta, wpL_witt, wpL_eta, smul_zero, add_zero, zero_add, hOw,
      (inI_iff _).1 (DI_br_wI a b p Q)] at hw
    have hwit : br a b (witt p) (witt P) = 0 := by rw [br_witt_witt, hw, map_zero]
    obtain ⟨lam, rfl⟩ := kernels_A a b p P hP0 hwit
    have hBr : ipL ((lam • br a b (witt P)) (eta Q)) = -(lam • MB a b P Q) := by
      rw [LinearMap.smul_apply, br_antisymm, br_eta_witt_MB, map_smul, map_neg, ipL_eta, smul_neg]
    have hz0 : ipL ((lam • br a b (witt P)) (witt P)) = 0 := by
      rw [LinearMap.smul_apply, br_self, smul_zero, map_zero]
    have hi := congrArg ipL hval
    simp only [map_add, LinearMap.add_apply, br_witt_witt, br_eta_witt_MB, br_II, hOI, DI_witt, DI_eta,
      ipL_witt, ipL_eta, map_smul, smul_zero, add_zero, zero_add] at hi
    refine ⟨ν, k - lam • Q, O, hO, ?_⟩
    rw [← hi, hBr, hz0, map_sub, map_smul]
    abel)
  -- conclusion: `Δ = ad p₀ + N₀ + ν₀ D_I`
  have hΔ2DI : ∀ x, Δ2 x = ν0 • DI x := by
    intro x
    have e1 : Δ2 x = eta (H (ipL x)) := by
      conv_lhs => rw [decompL x]
      rw [map_add, hΔ2w, zero_add, hΔ2I]; rfl
    rw [e1, DI_eq_eta x, hν0, map_smul]
  have hfinal : Δ = br a b (witt p0) + N0 + ν0 • DI := by
    apply LinearMap.ext; intro x
    have := hΔ2DI x
    simp only [Δ2, Δ1, LinearMap.sub_apply] at this
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    rw [← this]; abel
  rw [hfinal]
  exact isDerB_add a b _ _ (isDerB_add a b _ _ (der_ad a b _) hN0) (isDerB_smul a b ν0 _ (der_DI a b))

end Wab
