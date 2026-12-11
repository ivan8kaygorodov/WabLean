import WabLean.P8AutD
/-! Part 8: axiom audit (Lemma basic (B),(C); Cor. LieDelta δ=0; Cor. TPdelta "⇒";
  Cor. psi "iff"; Ex. circ-der in full; Thm aut-classes (D) group order). -/
-- Lemma lem:basic
#print axioms Wab.basic_B_perfect
#print axioms Wab.basic_B_kernel
#print axioms Wab.basic_C
-- Corollary cor:LieDelta (δ = 0) and Corollary cor:TPdelta
#print axioms Wab.lieDelta_zero
#print axioms Wab.TPdelta_dotU
#print axioms Wab.TPdelta_dotB
#print axioms Wab.TPdelta_starB
#print axioms Wab.TPdelta_circ
-- Corollary cor:psi
#print axioms Wab.BAct_iff
#print axioms Wab.psi_dot_star
#print axioms Wab.cor_psi
-- Example ex:circ-der
#print axioms Wab.circ_der_A_cond
#print axioms Wab.vA_eq
#print axioms Wab.circ_der_A_span
#print axioms Wab.circ_der_A_dim
#print axioms Wab.circ_der_B_cond
#print axioms Wab.vB_eq
#print axioms Wab.circ_der_B_span
#print axioms Wab.circ_der_B_dim
#print axioms Wab.circ_der_C_cond
#print axioms Wab.vC_eq
#print axioms Wab.circ_der_C_span
#print axioms Wab.circ_der_C_dim
-- Theorem thm:aut-classes (D)
#print axioms Wab.ori_comp
#print axioms Wab.autPlus_equiv
#print axioms Wab.autMinus_equiv
#print axioms Wab.aut_classes_D_order
