/-
  PART 8: Corollary cor:psi ("iff"): for `a ∉ ℤ`, `(W(a,0), ·_B) ≅ (W(a,1), ⋆_{B'})` iff
  `B, B'` satisfy (eq:B-act). The description of `Aut W(a,1)` enters as `HAutG a 1`.
-/
import WabLean.P8Delta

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

/-- the relation (eq:B-act): `B'η = σ_{ε,s,γ,μ}(Bη)`, i.e. `B' = μt^sB(γt^ε)`, with
`(ε,s) = (1,0)` or `(ε,s) = (-1,-2a)` (the condition `s + a = εa`). -/
def BAct (a : ℂ) (B B' : ℤ →₀ ℂ) : Prop :=
  ∃ (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧
    eta B' = sig ε s γ μ (eta B)

/-- (eq:B-act) in Laurent form -/
lemma BAct_iff (a : ℂ) (B B' : ℤ →₀ ℂ) :
    BAct a B B' ↔ ∃ (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧
      B' = shiftL s (μ • phiE ε γ B) := by
  unfold BAct
  refine exists_congr fun ε => exists_congr fun s => exists_congr fun γ => exists_congr fun μ => ?_
  rw [sig_eta]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => eta_injective h, fun h => by rw [h]⟩

noncomputable def psiInvB (a : ℂ) : Idx → W
  | (false, n) => single (false, n) 1
  | (true, m) => single (true, m) (1 / ((m:ℂ) + a))

noncomputable def psiInv (a : ℂ) : W →ₗ[ℂ] W := linearCombination ℂ (psiInvB a)

lemma psi_psiInv (a : ℂ) (ha : ∀ m : ℤ, (m:ℂ) + a ≠ 0) (x : W) : psi a (psiInv a x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single i c =>
    obtain ⟨_|_, n⟩ := i
    · simp [psiInv, psiInvB, linearCombination_single, psiB]
    · simp [psiInv, psiInvB, linearCombination_single, psiB, smul_single]
      rw [← Finsupp.single_add]; congr 1; have := ha n; field_simp

lemma psiInv_psi (a : ℂ) (ha : ∀ m : ℤ, (m:ℂ) + a ≠ 0) (x : W) : psiInv a (psi a x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single i c =>
    obtain ⟨_|_, n⟩ := i
    · simp [psiInv, psiInvB, linearCombination_single, psiB]
    · simp [psiInv, psiInvB, linearCombination_single, psiB, smul_single]
      rw [← Finsupp.single_add]; congr 1; have := ha n; field_simp

/-- `ψ(x ·_B y) = ψ(x) ⋆_B ψ(y)` -/
theorem psi_dot_star (a : ℂ) (B : ℤ →₀ ℂ) (x y : W) :
    psi a (dotB B x y) = starB a B (psi a x) (psi a y) := by
  simp only [dotB_apply, starB_apply]
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single l e =>
    wab_ind x i c => wab_ind y j d =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [eta, stB, psiB, DaB] <;> coef_tac

lemma sig_eta_smul (ε s : ℤ) (γ c μ : ℂ) (B : ℤ →₀ ℂ) :
    sig ε s γ (c * μ) (eta B) = c • sig ε s γ μ (eta B) := by
  rw [sig_eta, sig_eta, ← eta.map_smul]; congr 1
  rw [mul_smul]; unfold shiftL; rw [Finsupp.mapDomain_smul]

/-- Corollary cor:psi: for `a ∉ ℤ`, the transposed `1`-Poisson algebras `(W(a,0), ·_B)` and
`(W(a,1), ⋆_{B'})` are isomorphic iff `B` and `B'` satisfy (eq:B-act). -/
theorem cor_psi (a : ℂ) (ha : ∀ m : ℤ, (m:ℂ) + a ≠ 0) (HAut : HAutG a 1) (B B' : ℤ →₀ ℂ) :
    (∃ g : W →ₗ[ℂ] W, Function.Bijective g ∧ (∀ x y, g (br a 0 x y) = br a 1 (g x) (g y)) ∧
        ∀ x y, g (dotB B x y) = starB a B' (g x) (g y)) ↔ BAct a B B' := by
  constructor
  · rintro ⟨g, hgb, hgl, hgp⟩
    set φ := g ∘ₗ psiInv a
    have hφl : ∀ x y, φ (br a 1 x y) = br a 1 (φ x) (φ y) := by
      intro x y
      have : psiInv a (br a 1 x y) = br a 0 (psiInv a x) (psiInv a y) := by
        apply (Function.LeftInverse.injective (psiInv_psi a ha))
        rw [psi_hom, psi_psiInv a ha, psi_psiInv a ha, psi_psiInv a ha]
      simp only [φ, LinearMap.comp_apply, this, hgl]
    have hφp : ∀ x y, φ (starB a B x y) = starB a B' (φ x) (φ y) := by
      intro x y
      have : psiInv a (starB a B x y) = dotB B (psiInv a x) (psiInv a y) := by
        apply (Function.LeftInverse.injective (psiInv_psi a ha))
        rw [psi_dot_star, psi_psiInv a ha, psi_psiInv a ha, psi_psiInv a ha]
      simp only [φ, LinearMap.comp_apply, this, hgp]
    have hφb : Function.Bijective φ :=
      hgb.comp (Function.bijective_iff_has_inverse.2 ⟨psi a, psi_psiInv a ha, psiInv_psi a ha⟩)
    obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hφe⟩ := HAut φ ⟨hφl, hφb⟩
    obtain ⟨hNI, hNw, -⟩ := N_props a 1 k O hO
    set N := br a 1 (eta k) + O
    have hN1 : ∀ x, N (DI x) = 0 := fun x => by rw [DI_eq_eta]; exact hNI _
    have hN2 : ∀ x, DI (N x) = N x := fun x => (inI_iff _).2 (hNw x)
    have hEN : EN a 1 k O = LinearMap.id + N := by simp only [EN, N]; abel
    have key := (iso_C a ε s γ μ hε hγ hs B B' N hN1 hN2).1 (fun x y => by
      have := hφp x y
      rw [hφe, hEN] at this
      simpa using this)
    refine ⟨ε, s, γ, (ε:ℂ) * μ, hε, hγ, mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hμ, hs, ?_⟩
    rw [sig_eta_smul, key]
  · rintro ⟨ε, s, γ, μ, hε, hγ, hμ, hs, hB⟩
    have hεε : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hεμ : (ε:ℂ) * μ ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hμ
    refine ⟨sig ε s γ ((ε:ℂ) * μ) ∘ₗ psi a, ?_, fun x y => ?_, fun x y => ?_⟩
    · exact (isAutB_sig a 1 ε s γ _ hε hγ hεμ hs).2.comp
        (Function.bijective_iff_has_inverse.2 ⟨psiInv a, psiInv_psi a ha, psi_psiInv a ha⟩)
    · simp only [LinearMap.comp_apply, psi_hom]; exact sigma_hom a 1 ε s γ _ hε hs hγ _ _
    · simp only [LinearMap.comp_apply, psi_dot_star]
      have h0 : ∀ x : W, DI ((0 : W →ₗ[ℂ] W) x) = (0 : W →ₗ[ℂ] W) x := by simp
      have := (iso_C a ε s γ ((ε:ℂ) * μ) hε hγ hs B B' 0 (by simp) h0).2 (by
        rw [sig_eta_smul, smul_smul, hεε, one_smul, hB])
      simpa using this (psi a x) (psi a y)

end Wab
