/-
  PART 6: the description `HAutG a b` of `Aut W(a,b)` (Corollary cor:LieAut with `𝒩 = ad I + 𝒪`)
  derived, for all `a, b`, from Part 5 and the cited Theorems thm:LieQDer, thm:WittQDer, [bav16],
  thm:LieDer. Consequently Theorem thm:LieLocAut holds under these cited results only.
-/
import WabLean.P6LocAut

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

/-- a derivation mapping `W` into `I` and vanishing on `I` lies in `𝒩 = ad I + 𝒪` -/
theorem N_to_EN (a b : ℂ) (HD : HDerG a b) (N : W →ₗ[ℂ] W) (hNw : ∀ x, wpL (N x) = 0)
    (hNI : ∀ Q, N (eta Q) = 0) (hNd : IsDer a b N) :
    ∃ (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W), IsO a b O ∧ ∀ x, N x = br a b (eta k) x + O x := by
  obtain ⟨p, k, ν, O, hO, hN⟩ := HD N hNd
  obtain ⟨hOI, hOw, -, -⟩ := IsO_props a b O hO
  have hp : p = 0 := by
    have hw : ∀ n, wb p (single n 1) = 0 := by
      intro n
      have := hNw (L n)
      rw [hN, map_add, map_add, show DI (L n) = 0 by simp [L], smul_zero, map_zero, add_zero, hOw,
        add_zero, wpL_br, show wpL (L n) = single n 1 by unfold L; exact wpL_single_false n 1,
        map_add, wpL_witt, wpL_eta, add_zero] at this
      exact this
    ext i
    have c0 := wbv_coef p 0 0 i
    have c1 := wbv_coef p 0 1 i
    rw [hw, lmul_zero_left] at c0 c1
    simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, Finsupp.add_apply] at c0 c1 ⊢
    push_cast at c0 c1
    linear_combination c1 - c0
  subst hp
  have hν : ν = 0 := by
    have := hNI (single 0 1)
    rw [hN, map_zero, zero_add, br_II, zero_add, hOI, add_zero, DI_eta] at this
    have := congrArg (fun w : W => w (true, 0)) this
    simpa using this
  subst hν
  exact ⟨k, O, hO, fun x => by rw [hN x]; simp⟩

/-- `HAutG a b` from the cited results (all `a`, `b`). -/
theorem autG_of_cited (a b : ℂ) (HQ : HQDerG a b) (HW : HWittQDer) (HAW : HAutWitt)
    (HD : HDerG a b) : HAutG a b := by
  intro f hf
  set fe := LinearEquiv.ofBijective f hf.2
  have hfe : ∀ x y, fe (br a b x y) = br a b (fe x) (fe y) := fun x y => hf.1 x y
  -- in every case: `f = (id + N)σ` with `N` a derivation into `I` vanishing on `I`
  have core : ∃ (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧
      ∃ N : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧ IsDer a b N ∧
        ∀ x, fe x = sig ε s γ μ x + N (sig ε s γ μ x) := by
    by_cases hb0 : b = 0
    · subst hb0
      by_cases hint : ∃ A0 : ℤ, a = A0
      · obtain ⟨A0, rfl⟩ := hint
        exact lieAut_nec_b0Z A0 HQ HW HAW fe hfe
      · push Not at hint
        exact lieAut_nec_b0 a (fun n h => hint (-n) (by push_cast; linear_combination h)) HQ HW HAW fe hfe
    by_cases hb1 : b = 1
    · subst hb1
      by_cases hint : ∃ A0 : ℤ, a = A0
      · obtain ⟨A0, rfl⟩ := hint
        exact lieAut_nec_b1Z A0 HQ HW HAW fe hfe
      · push Not at hint
        exact lieAut_nec_b1 a (fun n h => hint (-n) (by push_cast; linear_combination h)) HQ HW HAW fe hfe
    exact lieAut_nec a b hb0 hb1 HQ HW HAW fe hfe
  obtain ⟨ε, s, γ, μ, hε, hγ, hμ, hs, N, hNw, hNI, hNd, hfN⟩ := core
  obtain ⟨k, O, hO, hNk⟩ := N_to_EN a b HD N hNw hNI hNd
  refine ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, LinearMap.ext fun x => ?_⟩
  have := hfN x
  simp only [fe, LinearEquiv.ofBijective_apply] at this
  rw [this, hNk]
  simp only [LinearMap.comp_apply, EN, LinearMap.add_apply, LinearMap.id_apply]
  abel

/-- Theorem thm:LieLocAut for all `a, b`, under the cited results only. -/
theorem lieLocAut_cited (a b : ℂ) (HQ : HQDerG a b) (HW : HWittQDer) (HAW : HAutWitt)
    (HD : HDerG a b) (Δ : W →ₗ[ℂ] W) (hΔ : ∀ x, ∃ f : W →ₗ[ℂ] W, IsAutB a b f ∧ Δ x = f x) :
    IsAutB a b Δ :=
  lieLocAutB a b (autG_of_cited a b HQ HW HAW HD) Δ hΔ

end Wab
