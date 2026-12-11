/-
  PART 7: Theorems thm:2locder, thm:2locaut for the transposed δ-Poisson algebras with `b ≠ -1`,
  and Corollary cor:local for all `a, b` (the four families of [kks26, Cor. 24] and the Lie algebra).
-/
import WabLean.P7TP

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace Wab
open Finsupp

/-- the four claims of Corollary cor:local for `(W(a,b), [ , ], mul)`: local and 2-local derivations
are derivations, local and 2-local automorphisms are automorphisms. -/
def LocProps (a b : ℂ) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) : Prop :=
  (∀ Δ : W →ₗ[ℂ] W, (∀ x, ∃ d, IsDerM a b mul d ∧ Δ x = d x) → IsDerM a b mul Δ) ∧
  (∀ Δ : W → W, (∀ x y, ∃ d, IsDerM a b mul d ∧ Δ x = d x ∧ Δ y = d y) →
    ∃ d, IsDerM a b mul d ∧ ∀ x, Δ x = d x) ∧
  (∀ Δ : W →ₗ[ℂ] W, (∀ x, ∃ f, IsAutM a b mul f ∧ Δ x = f x) → IsAutM a b mul Δ) ∧
  (∀ Δ : W → W, (∀ x y, ∃ f, IsAutM a b mul f ∧ Δ x = f x ∧ Δ y = f y) →
    ∃ f, IsAutM a b mul f ∧ ∀ x, Δ x = f x)

/-- Theorems thm:2locder and thm:2locaut for `(W(a,b), mul)`, `b ≠ -1`: a 2-local map is a map of the
Lie algebra (Lie case) and a local map of `mul`, hence a map of `mul` (local case). -/
theorem locprops_of (a b : ℂ) (hb : b ≠ -1) (HD : HDerG a b) (HAut : HAutG a b) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (hD : ∀ Δ : W →ₗ[ℂ] W, (∀ x, ∃ d, IsDerM a b mul d ∧ Δ x = d x) → IsDerM a b mul Δ)
    (hA : ∀ Δ : W →ₗ[ℂ] W, (∀ x, ∃ f, IsAutM a b mul f ∧ Δ x = f x) → IsAutM a b mul Δ) :
    LocProps a b mul := by
  refine ⟨hD, fun Δ hΔ => ?_, hA, fun Δ hΔ => ?_⟩
  · obtain ⟨g, hg, hgx⟩ := twoLocDerB a b hb HD Δ (fun x y => by
      obtain ⟨d, hd, h1, h2⟩ := hΔ x y; exact ⟨d, hd.1, h1, h2⟩)
    exact ⟨g, hD g (fun x => by obtain ⟨d, hd, h1, -⟩ := hΔ x x; exact ⟨d, hd, by rw [← hgx, h1]⟩), hgx⟩
  · obtain ⟨g, hg, hgx⟩ := twoLocAutB a b hb HAut Δ (fun x y => by
      obtain ⟨f, hf, h1, h2⟩ := hΔ x y; exact ⟨f, hf.1, h1, h2⟩)
    exact ⟨g, hA g (fun x => by obtain ⟨f, hf, h1, -⟩ := hΔ x x; exact ⟨f, hf, by rw [← hgx, h1]⟩), hgx⟩

lemma isDerM_zero (a b : ℂ) (d : W →ₗ[ℂ] W) : IsDerM a b 0 d ↔ IsDer a b d :=
  ⟨fun h => h.1, fun h => ⟨h, fun x y => by simp⟩⟩

lemma isAutM_zero (a b : ℂ) (f : W →ₗ[ℂ] W) : IsAutM a b 0 f ↔ IsAutB a b f :=
  ⟨fun h => h.1, fun h => ⟨h, fun x y => by simp⟩⟩

/-! ### The case `b = -1` from Parts 2 and 3 -/

lemma IsO_m1 (a : ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a (-1) O) : O = 0 := by
  rcases hO with h | ⟨A0, -, hb⟩
  · exact h
  · rcases hb with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num at h

lemma HDer_of_G (a : ℂ) (HD : HDerG a (-1)) :
    ∀ d, IsDer a (-1) d → ∃ (z : W) (ν : ℂ), d = br a (-1) z + ν • DI := by
  intro d hd
  obtain ⟨p, k, ν, O, hO, hdf⟩ := HD d hd
  have hO0 := IsO_m1 a O hO
  subst hO0
  exact ⟨witt p + eta k, ν, LinearMap.ext fun x => by rw [hdf]; simp⟩

lemma AutDescr_of_G (a : ℂ) (HAut : HAutG a (-1)) : AutDescr a := by
  intro f hf
  obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, rfl⟩ := HAut f hf
  have hO0 := IsO_m1 a O hO
  subst hO0
  refine ⟨k, ε, s, γ, μ, hε, hγ, hs, ?_⟩
  have : EN a (-1) k 0 = Ek a k := by simp [EN, Ek]
  rw [this]

lemma exists_j0 (a : ℂ) : ∃ j0 : ℤ, ∀ i : ℤ, 0 ≤ i → i ≤ 3 → (j0:ℂ) + a ≠ 1 + 2 * i := by
  by_cases h : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → ((0:ℤ):ℂ) + a ≠ 1 + 2 * i
  · exact ⟨0, h⟩
  · push Not at h
    obtain ⟨i0, -, -, hi0⟩ := h
    simp only [Int.cast_zero, zero_add] at hi0
    refine ⟨1, fun i _ _ hi => ?_⟩
    have : ((2 * i - 2 * i0 - 1 : ℤ) : ℂ) = 0 := by push_cast at hi ⊢; linear_combination hi0 - hi
    have := Int.cast_eq_zero.1 this
    omega

/-! ### Corollary cor:local -/

/-- Corollary cor:local: for the Lie algebra `W(a,b)` and for each of the four families of transposed
δ-Poisson structures of [kks26, Cor. 24] — (TP) `·_u` for `b = -1`, (D) `·_B` for `b ≠ -1`, (S) `⋆_B`
for `b = 1`, (Z) `∘_w` for `b = 1`, `a ∈ ℤ`, `w ≠ 0` — local and 2-local derivations (automorphisms)
are derivations (automorphisms). The cited Theorem thm:LieDer and Corollary cor:LieAut enter as
`HDerG`, `HAutG`. -/
theorem cor_local (a b : ℂ) (HD : HDerG a b) (HAut : HAutG a b) :
    LocProps a b 0 ∧
    (b = -1 → ∀ u : W, LocProps a b (dotU u)) ∧
    (b ≠ -1 → ∀ B : ℤ →₀ ℂ, LocProps a b (dotB B)) ∧
    (b = 1 → ∀ B : ℤ →₀ ℂ, LocProps a b (starB a B)) ∧
    (b = 1 → ∀ A0 : ℤ, a = A0 → ∀ w : W, w ≠ 0 → LocProps a b (circ A0 w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases hb : b = -1
    · subst hb
      obtain ⟨j0, hj⟩ := exists_j0 a
      have HDer := HDer_of_G a HD
      have HA := AutDescr_of_G a HAut
      refine ⟨fun Δ hΔ => ?_, fun Δ hΔ => ?_, fun Δ hΔ => ?_, fun Δ hΔ => ?_⟩
      · exact (isDerM_zero _ _ _).2 (lieLocDer a HDer Δ (fun x => by
          obtain ⟨d, hd, hx⟩ := hΔ x; exact ⟨d, hd.1, hx⟩))
      · obtain ⟨g, hg, hgx⟩ := thm_2locder a j0 hj HDer Δ (fun x y => by
          obtain ⟨d, hd, h1, h2⟩ := hΔ x y; exact ⟨d, hd.1, h1, h2⟩)
        exact ⟨g, (isDerM_zero _ _ _).2 hg, hgx⟩
      · exact (isAutM_zero _ _ _).2 (lieLocAut a HA Δ (fun x => by
          obtain ⟨f, hf, hx⟩ := hΔ x; exact ⟨f, hf.1, hx⟩))
      · obtain ⟨g, hg, hgx⟩ := thm_2locaut a j0 hj HA Δ (fun x y => by
          obtain ⟨f, hf, h1, h2⟩ := hΔ x y; exact ⟨f, hf.1, h1, h2⟩)
        exact ⟨g, (isAutM_zero _ _ _).2 hg, hgx⟩
    · exact locprops_of a b hb HD HAut 0
        (fun Δ hΔ => (isDerM_zero _ _ _).2 (lieLocDerB a b HD Δ (fun x => by
          obtain ⟨d, hd, hx⟩ := hΔ x; exact ⟨d, hd.1, hx⟩)))
        (fun Δ hΔ => (isAutM_zero _ _ _).2 (lieLocAutB a b HAut Δ (fun x => by
          obtain ⟨f, hf, hx⟩ := hΔ x; exact ⟨f, hf.1, hx⟩)))
  · intro hb u
    subst hb
    obtain ⟨j0, hj⟩ := exists_j0 a
    have HDer := HDer_of_G a HD
    have HA := AutDescr_of_G a HAut
    exact ⟨fun Δ hΔ => tpLocDer a j0 hj HDer u Δ hΔ, fun Δ hΔ => tp2locder a j0 hj HDer u Δ hΔ,
      fun Δ hΔ => tpLocAut a j0 hj HA u Δ hΔ, fun Δ hΔ => tp2locaut a j0 hj HA u Δ hΔ⟩
  · intro hb B
    exact locprops_of a b hb HD HAut (dotB B) (tpLocDer_dotB a b B HD) (tpLocAut_dotB a b B HAut)
  · intro hb B
    subst hb
    exact locprops_of a 1 (by norm_num) HD HAut (starB a B) (tpLocDer_starB a B HD) (tpLocAut_starB a B HAut)
  · intro hb A0 ha w hw
    subst hb; subst ha
    exact locprops_of _ 1 (by norm_num) HD HAut (circ A0 w) (tpLocDer_circ A0 HD w hw) (tpLocAut_circ A0 HAut w hw)

/-- Corollary cor:local under the cited results only (`HAutG` is derived, Part 6). -/
theorem cor_local_cited (a b : ℂ) (HQ : HQDerG a b) (HW : HWittQDer) (HAW : HAutWitt) (HD : HDerG a b) :
    LocProps a b 0 ∧
    (b = -1 → ∀ u : W, LocProps a b (dotU u)) ∧
    (b ≠ -1 → ∀ B : ℤ →₀ ℂ, LocProps a b (dotB B)) ∧
    (b = 1 → ∀ B : ℤ →₀ ℂ, LocProps a b (starB a B)) ∧
    (b = 1 → ∀ A0 : ℤ, a = A0 → ∀ w : W, w ≠ 0 → LocProps a b (circ A0 w)) :=
  cor_local a b HD (autG_of_cited a b HQ HW HAW HD)

/-- Lemma lem:kernels(D) in subspace form: `im M(P) + U ≠ ℂ[t^{±1}]` for every finite-dimensional
`U` with `dim U < wid(P)`, i.e. `codim im M(P) ≥ wid(P)`. -/
theorem kernels_D_dim (a b : ℂ) (P : ℤ →₀ ℂ) (hP : P ≠ 0) (U : Submodule ℂ (ℤ →₀ ℂ))
    [FiniteDimensional ℂ U] (hU : (Module.finrank ℂ U : ℤ) < dtop P - dbot P) :
    LinearMap.range (MB a b P) ⊔ U ≠ ⊤ := by
  classical
  haveI : Module.Free ℂ U := Module.Free.of_divisionRing ℂ U
  set bU := Module.finBasis ℂ U
  set s : Finset (ℤ →₀ ℂ) := Finset.univ.image (fun i => (bU i : ℤ →₀ ℂ))
  have hcard : s.card ≤ Module.finrank ℂ U := Finset.card_image_le.trans (by simp)
  have hspan : Submodule.span ℂ (s : Set (ℤ →₀ ℂ)) = U := by
    have h1 : (s : Set (ℤ →₀ ℂ)) = U.subtype '' Set.range bU := by
      ext y; simp [s]
    rw [h1, Submodule.span_image, bU.span_eq, Submodule.map_subtype_top]
  rw [← hspan]
  exact kernels_D a b P hP s (lt_of_le_of_lt (by exact_mod_cast hcard) hU)

end Wab
