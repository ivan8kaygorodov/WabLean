/-
  PART 5, §2: Corollary cor:LieQAut-m (b = -1), necessity and uniqueness;
  Lemma lem:conj (B) for `W(a,b)`.
  The cited Theorem thm:LieQDer (A) enters as the hypothesis `HQDerm`.
-/
import WabLean.P5Iso
import WabLean.P4Commutant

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

/-- Theorem thm:LieQDer (A) (cited, [kks26, Thm 23]), "⇒": every quasi-derivation of `W(a,-1)` is
`(ad z + νD_I + 2R_w, ad z + νD_I + R_w)`. -/
def HQDerm (a : ℂ) : Prop :=
  ∀ D G : W →ₗ[ℂ] W, IsQDer a (-1) D G → ∃ (z w : W) (ν : ℂ),
    (∀ x, G x = br a (-1) z x + ν • DI x + st w x) ∧ (∀ x, D x = br a (-1) z x + ν • DI x + (2:ℂ) • st w x)

/-- Lemma lem:conj (B) for `W(a,b)`: with `H = F𝖠⁻¹`, `(ad u ∘ H, H ∘ ad u)` is a quasi-derivation. -/
theorem conj_ad_W (a b : ℂ) (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (u : W) :
    IsQDer a b (br a b u ∘ₗ (F.toLinearMap ∘ₗ A.symm.toLinearMap))
      ((F.toLinearMap ∘ₗ A.symm.toLinearMap) ∘ₗ br a b u) := by
  intro x y
  obtain ⟨u0, rfl⟩ := F.surjective u
  obtain ⟨x0, rfl⟩ := F.surjective x
  obtain ⟨y0, rfl⟩ := F.surjective y
  have e : ∀ p q : W, A.symm (br a b (F p) (F q)) = br a b p q := fun p q => by
    rw [← h, LinearEquiv.symm_apply_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  rw [← h, ← h, ← h, ← map_add, der_ad a b u0 x0 y0]

/-- `R_w` with `w` invertible for the standard product -/
lemma st_inv_cancel (w w' z : W) (hw : st w w' = L 0) : st w' (st w z) = z := by
  rw [← st_assoc, st_comm w' w, hw, st_one]

/-- Corollary cor:LieQAut-m, necessity: every quasi-automorphism `(𝖠,F)` of `W(a,-1)` is
`(R_{w²}f, R_wf)` with `f ∈ Aut W(a,-1)` and `w` invertible. -/
theorem lieQAutm_nec (a : ℂ) (HQ : HQDerm a) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a (-1) x y) = br a (-1) (F x) (F y)) :
    ∃ (f : W →ₗ[ℂ] W) (w w' : W), IsAutW a f ∧ st w w' = L 0 ∧
      ∀ x, F x = st w (f x) ∧ A x = st (st w w) (f x) := by
  set H : W →ₗ[ℂ] W := F.toLinearMap ∘ₗ A.symm.toLinearMap
  -- `ad u ∘ H - H ∘ ad u = R_{v_u}`
  have hcomm : ∀ u, ∃ v, ∀ x, br a (-1) u (H x) - H (br a (-1) u x) = st v x := by
    intro u
    obtain ⟨z, w, ν, hG, hD⟩ := HQ _ _ (conj_ad_W a (-1) A F h u)
    refine ⟨w, fun x => ?_⟩
    have e1 := hD x; have e2 := hG x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 e2
    show br a (-1) u (F (A.symm x)) - F (A.symm (br a (-1) u x)) = st w x
    rw [e1, e2]; module
  have hH := lem_commutant a H hcomm
  set h0 := H (L 0)
  -- `h0` is invertible
  obtain ⟨x1, hx1⟩ : ∃ x1, H x1 = L 0 := ⟨A (F.symm (L 0)), by simp [H]⟩
  have hinv : st h0 x1 = L 0 := by rw [← hH, hx1]
  -- `F = R_{h0} 𝖠`
  have hF : ∀ x, F x = st h0 (A x) := by
    intro x; rw [← hH]; simp [H]
  -- `𝖠[x,y] = h0²[𝖠x,𝖠y]`
  have hA : ∀ x y, A (br a (-1) x y) = st (st h0 h0) (br a (-1) (A x) (A y)) := by
    intro x y; rw [h, hF, hF, lem_Rw_2]
  set f : W →ₗ[ℂ] W := st (st h0 h0) ∘ₗ A.toLinearMap
  have hf_hom : IsAut a (-1) f := by
    intro x y
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hA, lem_Rw_2, ← st_assoc]
  have e2 : st (st h0 h0) (st x1 x1) = L 0 := by
    rw [st_assoc, st_left_comm h0 x1 x1, ← st_assoc h0 x1, hinv, st_one]
  have e3 : st x1 (st h0 h0) = h0 := by rw [← st_assoc, st_comm x1 h0, hinv, st_one]
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe] at hxy
      have := congrArg (fun z => st (st x1 x1) z) hxy
      simp only [← st_assoc, st_comm (st x1 x1) (st h0 h0), e2, st_one] at this
      exact A.injective this
    · intro y
      refine ⟨A.symm (st (st x1 x1) y), ?_⟩
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rw [← st_assoc, e2, st_one]
  refine ⟨f, x1, h0, ⟨hf_hom, hf_bij⟩, by rw [st_comm, hinv], fun x => ⟨?_, ?_⟩⟩
  · simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hF, ← st_assoc, e3]
  · simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← st_assoc, st_comm (st x1 x1) (st h0 h0), e2, st_one]

/-- Corollary cor:LieQAut-m, uniqueness of the decomposition. -/
theorem lieQAutm_unique (f f' : W →ₗ[ℂ] W) (hf' : Function.Surjective f') (w w' v' : W)
    (hw' : st w' v' = L 0)
    (h1 : ∀ x, st w (f x) = st w' (f' x)) (h2 : ∀ x, st (st w w) (f x) = st (st w' w') (f' x)) :
    w = w' ∧ ∀ x, f x = f' x := by
  have key : ∀ y, st (st w' w') y = st (st w w') y := by
    intro y
    obtain ⟨x, rfl⟩ := hf' y
    rw [← h2, st_assoc, h1, ← st_assoc, st_comm w w']
  have e := key (L 0)
  rw [st_comm _ (L 0), st_one, st_comm _ (L 0), st_one] at e
  -- `w'(w' - w) = 0` and `w'` invertible
  have i1 : st v' (st w' w') = w' := by rw [← st_assoc, st_comm v' w', hw', st_one]
  have i2 : st v' (st w w') = w := by rw [st_comm w w', ← st_assoc, st_comm v' w', hw', st_one]
  have hww : w' = w := by rw [← i1, e, i2]
  rw [hww] at hw' h1
  refine ⟨hww.symm, fun x => ?_⟩
  have := congrArg (st v') (h1 x)
  rwa [st_inv_cancel w v' _ hw', st_inv_cancel w v' _ hw'] at this

end Wab
