/-
  PART 9, §3: the reduction to `a = 0` in Theorem thm:classcirc and Theorem thm:classification (E):
  by Lemma lem:basic (A), the shift `I_m ↦ I_{m+a}` identifies `(W(a,1), ∘_w)` with
  `(W(0,1), ∘_{w̃})`, and isomorphisms correspond to isomorphisms.
-/
import WabLean.P9Class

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

lemma shift_inv (k : ℤ) (x : W) : shift (-k) (shift k x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single i c =>
    obtain ⟨_|_, n⟩ := i
    · simp [shiftB]
    · simp [shiftB, smul_single]

lemma epsA_shift (B k : ℤ) (x : W) : epsA B (shift k x) = epsA (B - k) x := by
  unfold epsA
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]
  | single i c =>
    obtain ⟨_|_, n⟩ := i
    · simp [shiftB, single_apply]
    · simp only [shift_single, shiftB, Finsupp.smul_apply, single_apply, Prod.mk.injEq, true_and, smul_eq_mul]
      by_cases h : n = -(B - k)
      · rw [if_pos (by omega), if_pos h]; ring
      · rw [if_neg (by omega), if_neg h]; ring

lemma shift_circ (A k : ℤ) (w x y : W) :
    shift k (circ A w x y) = circ (A + k) (shift k w) (shift k x) (shift k y) := by
  rw [circ_apply, circ_apply, map_smul, epsA_shift, epsA_shift, add_sub_cancel_right]

/-- isomorphisms are transported along an isomorphism of Lie algebras `T : W(a,b) → W(a',b)`. -/
theorem isoP_transport (a a' b : ℂ) (T U : W →ₗ[ℂ] W) (hTU : ∀ x, U (T x) = x) (hUT : ∀ x, T (U x) = x)
    (hT : ∀ x y, T (br a b x y) = br a' b (T x) (T y)) (m1 m2 n1 n2 : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (h1 : ∀ x y, T (m1 x y) = n1 (T x) (T y)) (h2 : ∀ x y, T (m2 x y) = n2 (T x) (T y))
    (h : IsoP a b m1 m2) : IsoP a' b n1 n2 := by
  obtain ⟨g, hg, hgm⟩ := h
  have hU : ∀ x y, U (br a' b x y) = br a b (U x) (U y) := by
    intro x y; have := hT (U x) (U y); rw [hUT, hUT] at this; rw [← this, hTU]
  have hU1 : ∀ x y, U (n1 x y) = m1 (U x) (U y) := by
    intro x y; have := h1 (U x) (U y); rw [hUT, hUT] at this; rw [← this, hTU]
  refine ⟨T ∘ₗ g ∘ₗ U, ⟨fun x y => ?_, ?_⟩, fun x y => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [hU, hg.1, hT]
  · exact (Function.bijective_iff_has_inverse.2 ⟨U, hTU, hUT⟩).comp
      (hg.2.comp (Function.bijective_iff_has_inverse.2 ⟨T, hUT, hTU⟩))
  · simp only [LinearMap.comp_apply]; rw [hU1, hgm, h2]

/-- Theorem thm:classcirc, the reduction to `a = 0` (Lemma lem:basic (A)): for `a = A₀ ∈ ℤ`,
`(W(A₀,1),∘_w) ≅ (W(A₀,1),∘_{w'})` iff `(W(0,1),∘_{w̃}) ≅ (W(0,1),∘_{w̃'})`, where `w̃`, `w̃'` are the
images of `w`, `w'` under `I_m ↦ I_{m+A₀}`. -/
theorem classcirc_shift (A0 : ℤ) (w w' : W) :
    IsoP (A0:ℂ) 1 (circ A0 w) (circ A0 w') ↔
      IsoP 0 1 (circ 0 (shift (-A0) w)) (circ 0 (shift (-A0) w')) := by
  have hT : ∀ x y, shift (-A0) (br (A0:ℂ) 1 x y) = br 0 1 (shift (-A0) x) (shift (-A0) y) := by
    intro x y; rw [lem_basic_A]; push_cast; ring_nf
  have hT' : ∀ x y, shift A0 (br 0 1 x y) = br (A0:ℂ) 1 (shift A0 x) (shift A0 y) := by
    intro x y; rw [lem_basic_A]; ring_nf
  have i1 : ∀ x, shift A0 (shift (-A0) x) = x := fun x => by
    have := shift_inv (-A0) x; rwa [neg_neg] at this
  have i2 : ∀ x, shift (-A0) (shift A0 x) = x := shift_inv A0
  have c1 : ∀ v x y, shift (-A0) (circ A0 v x y) = circ 0 (shift (-A0) v) (shift (-A0) x) (shift (-A0) y) := by
    intro v x y; rw [shift_circ, add_neg_cancel]
  have c2 : ∀ v x y, shift A0 (circ 0 (shift (-A0) v) x y) = circ A0 v (shift A0 x) (shift A0 y) := by
    intro v x y; rw [shift_circ, i1, zero_add]
  constructor
  · exact isoP_transport (A0:ℂ) 0 1 (shift (-A0)) (shift A0) i1 i2 hT (circ A0 w) (circ A0 w')
      (circ 0 (shift (-A0) w)) (circ 0 (shift (-A0) w')) (c1 w) (c1 w')
  · exact isoP_transport 0 (A0:ℂ) 1 (shift A0) (shift (-A0)) i2 i1 hT' (circ 0 (shift (-A0) w))
      (circ 0 (shift (-A0) w')) (circ A0 w) (circ A0 w') (c2 w) (c2 w')

end Wab
