/-
  PART 9, §3: Theorem thm:classification — the summary of the isomorphism problem.
  The list of all transposed δ-Poisson structures on `W(a,b)` (and the values of `δ`) is the cited
  Theorem thm:TdPstructures; only "⊇" is proved in Lean (`Structures`). Here: the separation of the
  parts (A)–(E) and the classification within each part, assembled from P9Iso … P9Circ.
-/
import WabLean.P9Examples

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

/-- Theorem thm:classification (A): the algebra with the zero product is isomorphic only to itself. -/
theorem classif_zero (a b : ℂ) (m : W →ₗ[ℂ] W →ₗ[ℂ] W) : IsoP a b 0 m ↔ m = 0 := by
  constructor
  · rintro ⟨g, hg, hgm⟩
    obtain ⟨gi, -, -, hfg⟩ := isAutB_inv a b g hg
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have := hgm (gi x) (gi y)
    rw [hfg, hfg] at this
    simp only [LinearMap.zero_apply, map_zero] at this
    simp [← this]
  · rintro rfl; exact isoP_refl a b 0

lemma uact_bact0 (a : ℂ) (A B A' B' : ℤ →₀ ℂ) (h : UAct a A B A' B') : BAct 0 A A' := by
  obtain ⟨k, ε, s, γ, μ, hε, hγ, hμ, hs, rfl, -⟩ := h
  refine (BAct_iff 0 A _).2 ⟨ε, 0, γ, ε, hε, hγ, by rcases hε with rfl | rfl <;> norm_num, by simp, ?_⟩
  rw [shiftL_zero]

/-- Theorem thm:classification, separation of (B), (C), (D) for `b = -1`: the conditions `A = 0` and
`wid(A)` are isomorphism invariants of `W_{(A,B)}(a,-1)`. -/
theorem classif_sep_minus1 (a : ℂ) (AD : AutDescr a) (A B A' B' : ℤ →₀ ℂ)
    (h : IsoP a (-1) (Wu A B) (Wu A' B')) : (A = 0 ↔ A' = 0) ∧ (A ≠ 0 → wid A' = wid A) := by
  have hb := uact_bact0 a A B A' B' ((iso_Wu_iff a AD A B A' B').1 h)
  refine ⟨⟨fun h0 => by subst h0; exact bact_zero 0 A' hb, fun h0 => ?_⟩, fun hA => (bact_wid 0 A A' hA hb).2⟩
  by_contra hA; exact (bact_wid 0 A A' hA hb).1 h0

/-- Theorem thm:classification (B) for `b = -1`: `W_{(0,B)} ≅ W_{(0,B')}` iff (eq:B-act). -/
theorem classif_B_minus1 (a : ℂ) (AD : AutDescr a) (B B' : ℤ →₀ ℂ) :
    IsoP a (-1) (Wu 0 B) (Wu 0 B') ↔ BAct a B B' := by
  rw [iso_Wu_iff a AD, BAct_iff]
  constructor
  · rintro ⟨k, ε, s, γ, μ, hε, hγ, hμ, hs, hA, hB⟩
    refine ⟨ε, s, γ, μ, hε, hγ, hμ, hs, ?_⟩
    rw [hB, hA, map_zero, smul_zero, lmul_zero_left, map_zero, sub_zero]
  · rintro ⟨ε, s, γ, μ, hε, hγ, hμ, hs, hB⟩
    refine ⟨0, ε, s, γ, μ, hε, hγ, hμ, hs, by simp, ?_⟩
    rw [hB, lmul_zero_right, map_zero, sub_zero]

/-- Theorem thm:classification for `b = -1`, assembled:
(A) the zero product; separation of (B), (C), (D) by `A = 0` and `wid(A)`;
(B) `A = 0`: the classes of `B` are the orbits of (eq:B-act), whose normal forms are those of
Theorem thm:normalB (`normalB_A_exists`, `normalB_A_iff`, `normalB_B_exists`, `normalB_B_iff`);
(C) monomial `A`: the table of Theorem thm:monomial; (D) `wid(A) ≥ 1`: `B ∈ ℂ[t^{±1}]_J` modulo `G_A`. -/
theorem thm_classification_minus1 (a : ℂ) (AD : AutDescr a) :
    (∀ m, IsoP a (-1) 0 m ↔ m = 0) ∧
    (∀ A B A' B', IsoP a (-1) (Wu A B) (Wu A' B') → (A = 0 ↔ A' = 0) ∧ (A ≠ 0 → wid A' = wid A)) ∧
    (∀ B B', IsoP a (-1) (Wu 0 B) (Wu 0 B') ↔ BAct a B B') ∧
    (∀ (m : ℤ) (c : ℂ) B, c ≠ 0 → ∃ A' B', MonoNF a A' B' ∧ IsoP a (-1) (Wu (single m c) B) (Wu A' B')) ∧
    (∀ A B A' B', MonoNF a A B → MonoNF a A' B' → (IsoP a (-1) (Wu A B) (Wu A' B') ↔
      B' = B ∧ (A' = A ∨ ((∃ s : ℤ, (s:ℂ) = -2 * a) ∧ ∃ c, A = single 0 c ∧ A' = single 0 (-c))))) ∧
    (∀ (A : ℤ →₀ ℂ) (m0 d j0 : ℤ), HasWin A m0 d → 1 ≤ d → Admissible a j0 d →
      (∀ B, IsoP a (-1) (Wu A B) (Wu A (piJ a A j0 d B))) ∧
      (∀ B B', InJ j0 d B → InJ j0 d B' → (IsoP a (-1) (Wu A B) (Wu A B') ↔
        (∃ γ μ : ℂ, γ ≠ 0 ∧ μ ≠ 0 ∧ phiE 1 γ A = A ∧ B' = μ • phiE 1 γ B) ∨
        (∃ s : ℤ, (s:ℂ) = -2 * a ∧ ∃ γ μ : ℂ, γ ≠ 0 ∧ μ ≠ 0 ∧ ((-1:ℤ):ℂ) • phiE (-1) γ A = A ∧
          B' = piJ a A j0 d (shiftL s (μ • phiE (-1) γ B)))))) :=
  ⟨fun m => classif_zero a (-1) m,
   fun A B A' B' h => classif_sep_minus1 a AD A B A' B' h,
   fun B B' => classif_B_minus1 a AD B B',
   fun m c B hc => monomial_D_exists a m c hc B,
   fun A B A' B' h h' => monomial_D_unique a AD A B A' B' h h',
   fun A m0 d j0 hA hd hJ => ⟨fun B => typeIII_A a A m0 d j0 hA hd hJ B,
     fun B B' hB hB' => typeIII_C a AD A m0 d j0 hA hd hJ B B' hB hB'⟩⟩

/-- Theorem thm:classification for `b = 1`: (A) the zero product; (B) the structures `⋆_B` are
classified by (eq:B-act) (`thm_normalB`); (E) `⋆_B` (`B ≠ 0`) is never isomorphic to `∘_w`;
the structures `∘_w` on `W(0,1)` are classified by Theorem thm:classcirc. -/
theorem thm_classification_b1 (a : ℂ) (HAut : HAutG a 1) (A0 : ℤ) :
    (∀ m, IsoP a 1 0 m ↔ m = 0) ∧
    (∀ B B', IsoP a 1 (starB a B) (starB a B') ↔ BAct a B B') ∧
    (∀ B w, B ≠ 0 → ¬ IsoP a 1 (starB a B) (circ A0 w)) :=
  ⟨fun m => classif_zero a 1 m, fun B B' => iso_starB_iff a HAut B B',
   fun B w hB ⟨g, hg, hgm⟩ => star_not_iso_circ a A0 B hB w g hg.2.1 hgm⟩

/-- Theorem thm:classification for `b ≠ 1`: (A) the zero product; (B) the structures `·_B` are
classified by (eq:B-act), with the normal forms of Theorem thm:normalB. -/
theorem thm_classification_dot (a b : ℂ) (HAut : HAutG a b) :
    (∀ m, IsoP a b 0 m ↔ m = 0) ∧ (∀ B B', IsoP a b (dotB B) (dotB B') ↔ BAct a B B') :=
  ⟨fun m => classif_zero a b m, fun B B' => iso_dotB_iff a b HAut B B'⟩

end Wab
