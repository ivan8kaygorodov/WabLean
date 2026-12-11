/-
  PART 4: checks and axiom audit for §§4–5 (remaining parts), Lemma lem:window, Lemma lem:commutant.
-/
import WabLean.P4AutClasses
import WabLean.P4Commutant

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.longLine false

namespace Wab
open Finsupp

/-- the example after Proposition prop:SB: for `b = -5/2` (`c = -1/2`), `a = 1/2`, `B = 1 - t^{-1}`,
`(t - 2 + t^{-1}, 0)` and `(2 - 2t^{-1}, 1)` lie in `S_B^{(-1/2)}` (the bound `dim ≤ 2` is attained). -/
theorem SB_example_bound :
    LcL (1/2) (-1/2) 0 (single 1 1 - single 0 2 + single (-1) 1) (single 0 1 - single (-1) 1) = 0 ∧
    LcL (1/2) (-1/2) 1 (single 0 2 - single (-1) 2) (single 0 1 - single (-1) 1) = 0 := by
  constructor <;>
  · simp only [LcL, map_sub, map_add, DL_single, lmul_add_left, lmul_sub_left, lmul_sub_right,
      lmul_single_single]
    ext N; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, single_apply, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- negative control: `(2 - 2t^{-1}, 0)` is NOT in `S_B^{(-1/2)}`. -/
theorem SB_example_negative :
    LcL (1/2) (-1/2) 0 (single 0 2 - single (-1) 2) (single 0 1 - single (-1) 1) ≠ 0 := by
  intro h
  have := congrArg (fun Y : ℤ →₀ ℂ => Y 0) h
  simp only [LcL, map_sub, DL_single, lmul_sub_left, lmul_sub_right, lmul_single_single,
    Finsupp.sub_apply, Finsupp.smul_apply, single_apply, smul_eq_mul, Finsupp.zero_apply] at this
  norm_num at this

/-- Remark rem:standard, derivations: `Der W_{(1,0)}(a,-1) = span{ad L_0, D_I}` for `a ∉ ℤ`. -/
theorem rem_standard_der (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (ν : ℂ) (p k : ℤ →₀ ℂ) :
    (DL 0 (lmul p (single 0 1)) = 0 ∧ DL a (lmul p 0 + lmul k (single 0 1)) = ν • (0 : ℤ →₀ ℂ)) ↔
      (p = single 0 (p 0) ∧ k = 0) := by
  simpa using der_classes_C1 a ha 1 one_ne_zero 0 ν p k

end Wab

-- Laurent infrastructure and Lemma lem:window
#print axioms Wab.lmul_ne_zero
#print axioms Wab.lmul_cancel_left
#print axioms Wab.DL_lmul
#print axioms Wab.twoPt_lmul
#print axioms Wab.DL_ker_not_twoPt
#print axioms Wab.window_unique
#print axioms Wab.window_exists
#print axioms Wab.lem_window
#print axioms Wab.window_needs_admissible
-- §4
#print axioms Wab.brk_zero
#print axioms Wab.SB_B_bracket
#print axioms Wab.SB_B_ker
#print axioms Wab.SB_B_rank
#print axioms Wab.SB_C
#print axioms Wab.SB_example_bound
#print axioms Wab.SB_example_negative
#print axioms Wab.der_u_iff
#print axioms Wab.der_classes_Bii_inj
#print axioms Wab.der_classes_Bii_nonint
#print axioms Wab.der_classes_Bii_int
#print axioms Wab.der_classes_Bii_kappa
#print axioms Wab.der_classes_C1
#print axioms Wab.der_classes_C2
#print axioms Wab.der_classes_C3
#print axioms Wab.der_classes_D0
#print axioms Wab.der_classes_D1
#print axioms Wab.inJ_not_image
#print axioms Wab.rem_standard_der
#print axioms Wab.TPQDer_C_eps
#print axioms Wab.TPQDer_C
#print axioms Wab.TPdelta_Aiii
-- §5
#print axioms Wab.TPQAut_C
#print axioms Wab.TPQAut_A_full
#print axioms Wab.TPQAut_B_full
#print axioms Wab.TPQAut_C_full
#print axioms Wab.TPAut_B
#print axioms Wab.TPQAut_D_eps
#print axioms Wab.TPQAut_D
#print axioms Wab.TPAut_minus1_L
#print axioms Wab.aut_classes_A
#print axioms Wab.aut_classes_B
#print axioms Wab.stab_coef
#print axioms Wab.aut_classes_Bi
#print axioms Wab.aut_classes_Bii_plus
#print axioms Wab.aut_classes_Bii_minus
#print axioms Wab.aut_classes_C
#print axioms Wab.aut_classes_C1
#print axioms Wab.aut_classes_C2
#print axioms Wab.aut_classes_C3
#print axioms Wab.rem_standard_aut
#print axioms Wab.lem_HA_plus
#print axioms Wab.lem_HA_minus
#print axioms Wab.lem_HA_coset
#print axioms Wab.aut_classes_D_plus
#print axioms Wab.aut_classes_D_minus
#print axioms Wab.aut_classes_D_k_unique
#print axioms Wab.aut_classes_D_count
-- §2
#print axioms Wab.lem_commutant
