/-
  PART 7: Theorems thm:2locder and thm:2locaut for the Lie algebra `W(a,b)`, `b ≠ -1`.
-/
import WabLean.P7Core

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

lemma dbot_kgen (A0 : ℤ) (R : ℤ →₀ ℂ) (hR : R ≠ 0) (m : ℕ) : dbot (kgen A0 R m) = -A0 + m * dbot R := by
  rw [kgen, dbot_lmul _ _ (by simp) (lpow_ne_zero R hR m), dbot_lpow R hR,
    dbot_eq (single (-A0) (1:ℂ)) (-A0) (by simp) (fun j hj => by
      by_contra h; exact hj (single_eq_of_ne (by omega)))]

lemma InPi3_dbot_le (i : ℤ) (R : ℤ →₀ ℂ) (h : InPi3 i R) (hR : R ≠ 0) : dbot R ≤ i + 1 := by
  rcases InPi3_low i R h hR with h1 | h1
  · have := (dbot_spec R hR).2 i h1; omega
  · exact (dbot_spec R hR).2 _ h1

lemma InPi3_dbot_ge (i : ℤ) (R : ℤ →₀ ℂ) (h : InPi3 i R) (hR : R ≠ 0) : i ≤ dbot R :=
  (InPi3_supp i R h _ (dbot_spec R hR).1).1

/-- Theorem thm:2locder (Lie algebra, `b ≠ -1`): every 2-local derivation of `W(a,b)` is a derivation. -/
theorem twoLocDerB (a b : ℂ) (hb : b ≠ -1) (HD : HDerG a b) (Δ : W → W) (hΔ : IsTwoLocalDerB a b Δ) :
    ∃ d : W →ₗ[ℂ] W, IsDer a b d ∧ ∀ x, Δ x = d x := by
  choose Qt hQt using exists_test a b
  obtain ⟨d0, hd0, h0, h1⟩ := hΔ (witt (Pe 0) + eta (Qt 0)) (witt (Pe 1) + eta (Qt 1))
  set Δ' : W → W := fun x => Δ x - d0 x with hΔ'def
  have hΔ' : IsTwoLocalDerB a b Δ' := by
    intro x y; obtain ⟨d, hd, hx, hy⟩ := hΔ x y
    exact ⟨d - d0, isDerB_sub a b _ _ hd hd0, by simp [Δ', hx], by simp [Δ', hy]⟩
  have z0 : Δ' (witt (Pe 0) + eta (Qt 0)) = 0 := by simp [Δ', h0]
  have z1 : Δ' (witt (Pe (0+1)) + eta (Qt 1)) = 0 := by simp [Δ', h1]
  have zz : Δ' 0 = 0 := by obtain ⟨d, -, hx, -⟩ := hΔ' 0 0; rw [hx, map_zero]
  have hQ1 : ¬ InV a b (Pe (0+1)) (Qt 1) := by simpa using hQt 1
  have z34 : ∀ e : ℤ, (e = 3 ∨ e = 4) → Δ' (witt (Pe e) + eta (Qt e)) = 0 := by
    intro e he
    rcases core_A a b hb HD 0 (Or.inl rfl) (Qt 0) (Qt 1) (hQt 0) hQ1 Δ' hΔ' z0 z1 (Pe e) (Qt e) with
      h | ⟨-, hPi⟩ | ⟨hP0, -⟩
    · exact h
    · exact absurd hPi (Pe_notin e he)
    · exact absurd hP0 (Pe_ne_zero e)
  have z3 := z34 3 (Or.inl rfl)
  have z4 : Δ' (witt (Pe (3+1)) + eta (Qt 4)) = 0 := by simpa using z34 4 (Or.inr rfl)
  have hQ4 : ¬ InV a b (Pe (3+1)) (Qt 4) := by simpa using hQt 4
  have hall : ∀ x, Δ' x = 0 := by
    intro x
    rw [decompL x]
    set P := wpL x
    set Q := ipL x
    by_contra hne
    have c0 := core_A a b hb HD 0 (Or.inl rfl) (Qt 0) (Qt 1) (hQt 0) hQ1 Δ' hΔ' z0 z1 P Q
    have c3 := core_A a b hb HD 3 (Or.inr rfl) (Qt 3) (Qt 4) (hQt 3) hQ4 Δ' hΔ' z3 z4 P Q
    rcases c0 with h | ⟨hP, hPi⟩ | ⟨hP, A0, m, ha, hbm, hm, R, hR, hRi, c, hc⟩
    · exact hne h
    · rcases c3 with h' | ⟨-, hPi'⟩ | ⟨hP', -⟩
      · exact hne h'
      · exact hP (Pi_inter P hPi hPi')
      · exact hP hP'
    · rcases c3 with h' | ⟨hP', -⟩ | ⟨-, A1, m1, ha1, hbm1, hm1, R', hR', hRi', c', hc'⟩
      · exact hne h'
      · exact hP' hP
      · have hA : A1 = A0 := Int.cast_injective (α := ℂ) (ha1.symm.trans ha)
        have hmm : m1 = m := by exact_mod_cast (show (m1:ℂ) = m by linear_combination hbm1 - hbm)
        subst hA; subst hmm
        have hQ0 : Q ≠ 0 := by
          intro hq; apply hne; rw [hP, hq, map_zero, map_zero, add_zero]; exact zz
        have hc0 : c ≠ 0 := by rintro rfl; apply hQ0; rw [hc, zero_smul]
        have hc0' : c' ≠ 0 := by rintro rfl; apply hQ0; rw [hc', zero_smul]
        have e1 : dbot Q = -A1 + m1 * dbot R := by
          rw [hc, dbot_smul' _ hc0 _ (kgen_ne_zero A1 R hR m1), dbot_kgen A1 R hR]
        have e2 : dbot Q = -A1 + m1 * dbot R' := by
          rw [hc', dbot_smul' _ hc0' _ (kgen_ne_zero A1 R' hR' m1), dbot_kgen A1 R' hR']
        have l1 := InPi3_dbot_le 0 R hRi hR
        have l2 := InPi3_dbot_ge 3 R' hRi' hR'
        have hm' : (1:ℤ) ≤ m1 := by exact_mod_cast hm
        nlinarith
  exact ⟨d0, hd0, fun x => by have := hall x; simp only [Δ'] at this; exact sub_eq_zero.1 this⟩

/-- the inverse of an automorphism is an automorphism -/
lemma isAutB_inv (a b : ℂ) (f : W →ₗ[ℂ] W) (hf : IsAutB a b f) :
    ∃ g : W →ₗ[ℂ] W, IsAutB a b g ∧ (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) := by
  set e := LinearEquiv.ofBijective f hf.2
  refine ⟨e.symm.toLinearMap, ?_, fun x => e.symm_apply_apply x, fun x => e.apply_symm_apply x⟩
  refine isAutB_of_inv a b _ f (fun x y => ?_) (fun x => e.apply_symm_apply x) (fun x => e.symm_apply_apply x)
  apply hf.2.1
  have h1 : ∀ z, f (e.symm.toLinearMap z) = z := fun z => e.apply_symm_apply z
  rw [h1, hf.1, h1, h1]

/-- Theorem thm:2locaut (Lie algebra, `b ≠ -1`): every 2-local automorphism of `W(a,b)` is an automorphism. -/
theorem twoLocAutB (a b : ℂ) (hb : b ≠ -1) (HAut : HAutG a b) (Δ : W → W) (hΔ : IsTwoLocalAutB a b Δ) :
    ∃ f : W →ₗ[ℂ] W, IsAutB a b f ∧ ∀ x, Δ x = f x := by
  choose Qt hQt using exists_test a b
  obtain ⟨f0, hf0, h0, h1⟩ := hΔ (witt (Pe 0) + eta (Qt 0)) (witt (Pe 1) + eta (Qt 1))
  obtain ⟨g0, hg0, hgf, hfg⟩ := isAutB_inv a b f0 hf0
  set Δ' : W → W := fun x => g0 (Δ x) with hΔ'def
  have hΔ' : IsTwoLocalAutB a b Δ' := by
    intro x y; obtain ⟨f, hf, hx, hy⟩ := hΔ x y
    exact ⟨g0 ∘ₗ f, isAutB_comp a b _ _ hg0 hf, by simp [Δ', hx], by simp [Δ', hy]⟩
  have z0 : Δ' (witt (Pe 0) + eta (Qt 0)) = witt (Pe 0) + eta (Qt 0) := by simp [Δ', h0, hgf]
  have z1 : Δ' (witt (Pe (0+1)) + eta (Qt 1)) = witt (Pe (0+1)) + eta (Qt 1) := by simp [Δ', h1, hgf]
  have hQ1 : ¬ InV a b (Pe (0+1)) (Qt 1) := by simpa using hQt 1
  have z34 : ∀ e : ℤ, (e = 3 ∨ e = 4) → Δ' (witt (Pe e) + eta (Qt e)) = witt (Pe e) + eta (Qt e) := by
    intro e he
    exact core_B a b hb HAut 0 (Or.inl rfl) (Qt 0) (Qt 1) (hQt 0) hQ1 Δ' hΔ' z0 z1 (Pe e) (Qt e)
      (fun h => Pe_notin e he h.2)
  have z3 := z34 3 (Or.inl rfl)
  have z4 : Δ' (witt (Pe (3+1)) + eta (Qt 4)) = witt (Pe (3+1)) + eta (Qt 4) := by simpa using z34 4 (Or.inr rfl)
  have hQ4 : ¬ InV a b (Pe (3+1)) (Qt 4) := by simpa using hQt 4
  have hall : ∀ x, Δ' x = x := by
    intro x
    rw [decompL x]
    by_cases hx : wpL x ≠ 0 ∧ InPi3 0 (wpL x)
    · exact core_B a b hb HAut 3 (Or.inr rfl) (Qt 3) (Qt 4) (hQt 3) hQ4 Δ' hΔ' z3 z4 _ _
        (fun h => hx.1 (Pi_inter _ hx.2 h.2))
    · exact core_B a b hb HAut 0 (Or.inl rfl) (Qt 0) (Qt 1) (hQt 0) hQ1 Δ' hΔ' z0 z1 _ _ hx
  exact ⟨f0, hf0, fun x => by have := congrArg f0 (hall x); simp only [Δ', hfg] at this; exact this⟩

end Wab
