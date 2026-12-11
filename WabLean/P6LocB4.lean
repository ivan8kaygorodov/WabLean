/-
  PART 6: Lemma lem:localinner-b, assembled: if `U(P) ∈ V(P)` for every `P`, then
  `U(P)η = N(P)` for some `N = ad(k₀η) + O₀ ∈ 𝒩`.
-/
import WabLean.P6LocB3

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false
set_option linter.unusedVariables false

namespace Wab
open Finsupp Classical

/-- Lemma lem:localinner-b: if `U(P) ∈ V(P)` for every `P ∈ ℂ[t^{±1}]`, then there are `k₀` and
`O₀ ∈ 𝒪` with `U(P)η = [k₀η, P] + O₀(P)` for all `P` (i.e. `U(P)η = N(P)`, `N ∈ 𝒩`). -/
theorem localinnerB (a b : ℂ) (U : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (hU : ∀ P, InV a b P (U P)) :
    ∃ (k0 : ℤ →₀ ℂ) (O0 : W →ₗ[ℂ] W), IsO a b O0 ∧
      ∀ P, eta (U P) = br a b (eta k0) (witt P) + O0 (witt P) := by
  set exc : ℤ → Prop := fun j => ∃ A0 : ℤ, a = A0 ∧ (b = 0 ∨ b = 1 ∨ b = 2) ∧ j = -A0
  have exc_unique : ∀ j j', exc j → exc j' → j = j' := by
    rintro j j' ⟨A0, ha, -, rfl⟩ ⟨A1, ha', -, rfl⟩
    rw [Int.cast_injective (ha.symm.trans ha')]
  have hL : ∀ m, L m = witt (single m 1) := fun m => by simp [L]
  have perj : ∀ j, ∃ (κ : ℂ) (O : W →ₗ[ℂ] W), IsO a b O ∧ (¬ exc j → O = 0) ∧
      ∀ n, U (single n 1) (n + j) = κ * ((j:ℂ) + a + b * n) + (O (L n)) (true, n + j) := by
    intro j
    by_cases hj : exc j
    · obtain ⟨A0, rfl, hb, rfl⟩ := hj
      obtain ⟨κ, O, hO, hval⟩ := locB_exc A0 b hb (fun n => U (single n 1) (n - A0)) (by
        intro n r hr hn hn2
        have := hom_red (A0:ℂ) b U hU (-A0) (single n 1 + single (n + r) 1 + single (n + 2 * r) 1)
        simp only [map_add, Uj_single, ← sub_eq_add_neg] at this
        exact this)
      refine ⟨κ, O, hO, fun h => absurd ⟨A0, rfl, hb, rfl⟩ h, fun n => ?_⟩
      have := hval n
      rw [← sub_eq_add_neg, this]; push_cast; ring
    · obtain ⟨κ, hκ⟩ := locB_general a b j (fun n => U (single n 1) (n + j))
        (fun A0 ha hb h0 => hj ⟨A0, ha, hb, by omega⟩) (by
          intro n r hr
          have := hom_red a b U hU j (single n 1 + single (n + r) 1)
          simp only [map_add, Uj_single] at this
          exact this)
      exact ⟨κ, 0, IsO_zero a b, fun _ => rfl, fun n => by rw [hκ n]; simp⟩
  choose κf Of hOf hOexc hval using perj
  set κ' : ℤ → ℂ := fun j => if exc j then κf j else
    if U (single 0 1) j = 0 ∧ U (single 1 1) (1 + j) = 0 then 0 else κf j
  have valid : ∀ j, ¬ exc j → ∀ n, U (single n 1) (n + j) = κ' j * ((j:ℂ) + a + b * n) := by
    intro j hj n
    have hv : ∀ m, U (single m 1) (m + j) = κf j * ((j:ℂ) + a + b * m) := by
      intro m; rw [hval j m, hOexc j hj]; simp
    simp only [κ', if_neg hj]
    split_ifs with hz
    · obtain ⟨h0, h1⟩ := hz
      have e0 := hv 0; have e1 := hv 1
      rw [show (0:ℤ) + j = j by ring, h0] at e0; rw [h1] at e1
      rw [hv n, zero_mul]
      by_cases hk : κf j = 0
      · rw [hk, zero_mul]
      · have c0 : (j:ℂ) + a = 0 := by
          have := (mul_eq_zero.1 e0.symm).resolve_left hk; simpa using this
        have c1 : b = 0 := by
          have := (mul_eq_zero.1 e1.symm).resolve_left hk; push_cast at this; linear_combination this - c0
        rw [c1, c0]; ring
    · exact hv n
  -- finite support of `κ'`
  set excFin : Finset ℤ := if h : ∃ j, exc j then {h.choose} else ∅
  have hfin : (Function.support κ').Finite := by
    apply Set.Finite.subset (((U (single 0 1)).support ∪ (U (single 1 1)).support.image (fun i => i - 1)
      ∪ excFin) : Finset ℤ).finite_toSet
    intro j hj
    simp only [Function.mem_support] at hj
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff,
      Finset.mem_image]
    by_cases he : exc j
    · right
      have hex : ∃ j, exc j := ⟨j, he⟩
      simp only [excFin, dif_pos hex, Finset.mem_singleton]
      exact exc_unique _ _ he hex.choose_spec
    · simp only [κ', if_neg he] at hj
      split_ifs at hj with hz
      · exact absurd rfl hj
      · left
        by_cases h0 : U (single 0 1) j = 0
        · right; refine ⟨1 + j, ?_, by ring⟩
          intro h1; exact hz ⟨h0, h1⟩
        · left; exact h0
  set k0 : ℤ →₀ ℂ := Finsupp.ofSupportFinite κ' hfin
  have hk0 : ∀ j, k0 j = κ' j := fun j => by simp [k0, Finsupp.ofSupportFinite_coe]
  set O0 : W →ₗ[ℂ] W := if h : ∃ j, exc j then Of h.choose else 0
  have hO0 : IsO a b O0 := by
    simp only [O0]; split_ifs with h
    · exact hOf _
    · exact IsO_zero a b
  have hO0z : ∀ n j, ¬ exc j → (O0 (L n)) (true, n + j) = 0 := by
    intro n j hj
    simp only [O0]
    split_ifs with h
    · obtain ⟨A0, ha, hb, hjA⟩ := h.choose_spec
      have hO := hOf h.choose
      rw [ha] at hO
      rw [hL n, IsO_coef A0 b _ hO, single_apply, if_neg, mul_zero]
      intro h0; apply hj; exact ⟨A0, ha, hb, by omega⟩
    · simp
  refine ⟨k0, O0, hO0, fun P => ?_⟩
  have key : eta ∘ₗ U = (br a b (eta k0)) ∘ₗ witt + O0 ∘ₗ witt := by
    apply Finsupp.lhom_ext; intro n c
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    rw [← Finsupp.smul_single_one n c, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    obtain ⟨-, hOw, -, -⟩ := IsO_props a b O0 hO0
    ext ⟨t, N⟩
    rcases t with _ | _
    · rw [eta_apply_false, Finsupp.add_apply, ← hL, br_eta_L_false, zero_add]
      have := congrArg (fun y : ℤ →₀ ℂ => y N) (hOw (L n)) ; simpa [wpL_apply] using this.symm
    · rw [eta_apply_true, Finsupp.add_apply, ← hL, br_eta_L_true, hk0]
      obtain ⟨j, rfl⟩ : ∃ j, N = n + j := ⟨N - n, by ring⟩
      rw [show n + j - n = j by ring]
      by_cases he : exc j
      · have hex : ∃ j, exc j := ⟨j, he⟩
        have hch : hex.choose = j := exc_unique _ _ hex.choose_spec he
        simp only [κ', if_pos he, O0, dif_pos hex, hch]
        rw [hval j n]; ring
      · rw [valid j he n, hO0z n j he]; ring
  exact congrArg (fun F => F P) key

end Wab
