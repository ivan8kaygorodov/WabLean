/-
  Part 5 (Checks): negative controls and the axiom audit of every theorem.
-/
import WabLean.Twists
import WabLean.Sequences

namespace Wab
open Finsupp

/-- FINDING (typo in the proof of Lemma 2): the printed value "`-m` on both sides" is false.
For `a = 0`, `n = 0`, `i = 1`, `m = 0` the left-hand side is `-I_1 ≠ 0 = -m·I_1`. -/
theorem lem_Rw_example_printed_value_false :
    ¬ (∀ (a : ℂ) (n i m : ℤ),
      br a (-1) (L n) (st (I i) (L m)) - st (I i) (br a (-1) (L n) (L m)) =
        (-(m:ℂ)) • I (n+m+i)) := by
  intro h
  have h1 := h 0 0 1 0
  rw [lem_Rw_3_example] at h1
  have := congrArg (fun z : W => z (true, 1)) h1
  simp [I] at this

/-- non-vacuity of Lemma lem:recurrence: the hypothesis is satisfiable for `θ = 1`
(`a_0 = e`, all other `a_r = 0`). -/
example : ∃ a : ℤ → ℂ, {r | a r ≠ 0}.Finite ∧
    ∀ r : ℤ, ((1:ℂ) + r) * a r + ((1:ℂ) + r - 2) * a (r - 1) = if r = 0 then 1 else 0 := by
  refine ⟨fun r => if r = 0 then 1 else 0, ?_, ?_⟩
  · apply Set.Finite.subset (Set.finite_singleton (0:ℤ)); intro r hr; by_contra h; simp_all
  · intro r
    by_cases h0 : r = 0
    · subst h0; simp
    · by_cases h1 : r = 1
      · subst h1; simp; norm_num
      · simp [h0, show r - 1 ≠ 0 by omega]

end Wab

-- Axiom audit
#print axioms Wab.jacobi
#print axioms Wab.br_self
#print axioms Wab.lem_basic_A
#print axioms Wab.st_comm
#print axioms Wab.st_assoc
#print axioms Wab.st_one
#print axioms Wab.lem_Rw_1
#print axioms Wab.lem_Rw_2
#print axioms Wab.lem_Rw_3
#print axioms Wab.lem_Rw_3_example
#print axioms Wab.lem_Rw_example_printed_value_false
#print axioms Wab.sigma_hom
#print axioms Wab.sigma_st3
#print axioms Wab.psi_hom
#print axioms Wab.psi_injective
#print axioms Wab.tdp_dotU
#print axioms Wab.tdp_dotB
#print axioms Wab.tdp_starB
#print axioms Wab.tdp_circ
#print axioms Wab.qder_T_R
#print axioms Wab.qder_RK
#print axioms Wab.qder_E1
#print axioms Wab.qder_E2a
#print axioms Wab.qder_E2q
#print axioms Wab.qder_E3
#print axioms Wab.qder_E4
#print axioms Wab.qder_E5
#print axioms Wab.qder_E6
#print axioms Wab.qder_E7
#print axioms Wab.der_DI
#print axioms Wab.der_O1
#print axioms Wab.der_O2
#print axioms Wab.der_O3
#print axioms Wab.der_O4
#print axioms Wab.not_der_O3_b0
#print axioms Wab.der_ad
#print axioms Wab.aut_exp_ad
#print axioms Wab.aut_id_add_O
#print axioms Wab.sigma_dotU
#print axioms Wab.sigma_Da
#print axioms Wab.sigma_starB
#print axioms Wab.dotB_eta
#print axioms Wab.transport
#print axioms Wab.example_inner
#print axioms Wab.qaut_Rw
#print axioms Wab.twist_T1
#print axioms Wab.twist_T2
#print axioms Wab.twist_T3
#print axioms WabAbstract.conj_inv
#print axioms WabAbstract.conj_qder
#print axioms WabAbstract.conj_ad
#print axioms WabAbstract.qaut_id_add
#print axioms WabAbstract.qaut_comp
#print axioms WabAbstract.delta_iff
#print axioms Wab.lem_recurrence
#print axioms Wab.lem_monomial
#print axioms Wab.twopoint_seq
#print axioms Wab.lem_twopoint
#print axioms Wab.lem_crossing
#print axioms Wab.lem_test_m_A
