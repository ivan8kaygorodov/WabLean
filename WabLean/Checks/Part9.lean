import WabLean.P9CircShift
/-! Part 9: axiom audit for the classification part of §3 (Thms normalB, monomial, typeIII,
  classcirc, classification; Prop. flip; Ex. typeIII, Ex. SB; the Example after aut-classes;
  the Remark after TPAut), with negative controls and non-vacuity checks. -/
-- isomorphism as an orbit problem (Theorem thm:iso as a classification statement)
#print axioms Wab.isoP_symm
#print axioms Wab.iso_dotB_iff
#print axioms Wab.iso_starB_iff
#print axioms Wab.iso_diaB_iff
#print axioms Wab.iso_Wu_iff
-- Theorem thm:normalB
#print axioms Wab.bact_wid
#print axioms Wab.normalB_A_exists
#print axioms Wab.normalB_A_iff
#print axioms Wab.normalB_B_exists
#print axioms Wab.normalB_B_iff
#print axioms Wab.thm_normalB
-- Theorem thm:monomial
#print axioms Wab.monomial_A
#print axioms Wab.monomial_B
#print axioms Wab.monomial_B_inv
#print axioms Wab.monomial_C
#print axioms Wab.monomial_D_exists
#print axioms Wab.monomial_D_unique
-- Theorem thm:typeIII, Proposition prop:flip, Example ex:typeIII
#print axioms Wab.piJ_unique
#print axioms Wab.piJ_add
#print axioms Wab.typeIII_A
#print axioms Wab.typeIII_B
#print axioms Wab.typeIII_C
#print axioms Wab.typeIII_zero
#print axioms Wab.HA_plus_finite
#print axioms Wab.HA_minus_finite
#print axioms Wab.typeIII_equiv
#print axioms Wab.flip_symm
#print axioms Wab.flip_A
#print axioms Wab.flip_B
#print axioms Wab.flip_B_proj
#print axioms Wab.exIII_1
#print axioms Wab.exIII_2
#print axioms Wab.exIII_3
-- Theorem thm:classcirc
#print axioms Wab.circ_f
#print axioms Wab.classcirc_A
#print axioms Wab.classcirc_i
#print axioms Wab.classcirc_ii_exists
#print axioms Wab.classcirc_mono_norm
#print axioms Wab.classcirc_ii_unique
#print axioms Wab.classcirc_iii_exists
#print axioms Wab.classcirc_iii_iff
#print axioms Wab.classcirc_iv_exists
#print axioms Wab.classcirc_iv_iff
#print axioms Wab.classcirc_GP_finite
#print axioms Wab.cact_P0
#print axioms Wab.cact_mono_deg
#print axioms Wab.isoP_transport
#print axioms Wab.classcirc_shift
-- Theorem thm:classification
#print axioms Wab.classif_zero
#print axioms Wab.classif_sep_minus1
#print axioms Wab.thm_classification_minus1
#print axioms Wab.thm_classification_b1
#print axioms Wab.thm_classification_dot
-- Example ex:SB, the Example after aut-classes, the Remark after TPAut
#print axioms Wab.exSB_1
#print axioms Wab.exSB_2
#print axioms Wab.exSB_3
#print axioms Wab.ex_aut_tj
#print axioms Wab.ex_aut_Bp_finite
#print axioms Wab.rem_sig_Rw
#print axioms Wab.rem_Rv_aut
#print axioms Wab.rem_Rw_unique

namespace Wab
open Finsupp

/-- negative control (Theorem thm:normalB (A)): for `2a ∉ ℤ` the monomials `1` and `t` are not
equivalent under (eq:B-act). -/
example : ¬ BAct (1/3) (single 0 1) (single 1 1) := by
  rw [normalB_A_iff]; push_cast; norm_num

/-- non-vacuity (Theorem thm:normalB (A)): for `a = 1/2` the flip `t^0 ~ t^{-1}` does occur. -/
example : BAct (1/2) (single 0 1) (single (-1) 1) := by
  rw [normalB_A_iff]; right; push_cast; norm_num

/-- negative control (Theorem thm:normalB (B)): `1 + t` and `1 + 2t + t²`-type data of different
width are never equivalent: the width is invariant. -/
example : ¬ BAct 0 (single 0 1 + single 1 1) (single 0 1 + single 2 1) := by
  intro h
  have := (bact_wid 0 _ _ (by intro h0; have := DFunLike.congr_fun h0 0; simp at this) h).2
  have w1 : wid (single 0 1 + single 1 1 : ℤ →₀ ℂ) = 1 :=
    IsNF.wid_eq (p := 0) (by norm_num) ⟨fun j hj => by
      simp only [Finsupp.add_apply, single_apply] at hj; split_ifs at hj <;> first | omega | simp at hj,
      by simp, by simp⟩
  have w2 : wid (single 0 1 + single 2 1 : ℤ →₀ ℂ) = 2 :=
    IsNF.wid_eq (p := 0) (by norm_num) ⟨fun j hj => by
      simp only [Finsupp.add_apply, single_apply] at hj; split_ifs at hj <;> first | omega | simp at hj,
      by simp, by simp⟩
  rw [w1, w2] at this; omega

/-- negative control (Example ex:typeIII (2)): the right-hand side is not trivial:
`1 + t` and `1 + 2t` are not related. -/
example : ¬ ∃ μ σ : ℂ, μ ≠ 0 ∧ (σ = 1 ∨ σ = -1) ∧ (2:ℂ) = μ * 1 ∧ (1:ℂ) = σ * μ * 1 := by
  rintro ⟨μ, σ, -, hσ, h1, h2⟩
  rcases hσ with rfl | rfl <;> norm_num at h1 h2 <;> rw [← h1] at h2 <;> norm_num at h2

/-- non-vacuity (Theorem thm:classcirc (B)(iii)): `q' = iq` is allowed (`i ∈ U_4`). -/
example (q : ℂ) : ∃ ζ : ℂ, ζ ^ 4 = 1 ∧ Complex.I * q = ζ * q :=
  ⟨Complex.I, by rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num, rfl⟩

/-- negative control (Theorem thm:classcirc (B)(iii)): `q' = 2q` (`q ≠ 0`) is not of this form. -/
example : ¬ ∃ ζ : ℂ, ζ ^ 4 = 1 ∧ (2:ℂ) * 1 = ζ * 1 := by
  rintro ⟨ζ, h4, h⟩
  rw [mul_one, mul_one] at h; rw [← h] at h4; norm_num at h4

end Wab
