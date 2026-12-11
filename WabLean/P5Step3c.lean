/-
  PART 5, §2: Theorem thm:LieQAut, necessity — step (3), case `b = 1` (twist (T3)).
-/
import WabLean.P5Step3b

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

/-- Step (3), case `b = 1`: `F(I_m) = μγ^mI_{εm+e}`, `(m+a)𝖠(I_m) = λεμγ^m(εm+e+a+k)I_{εm+k+e}`. -/
theorem step3_T3 (a : ℂ) (HQ : HQDerG a 1) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a 1 x y) = br a 1 (F x) (F y)) (lam γ : ℂ) (k ε : ℤ) (hl : lam ≠ 0)
    (hγ : γ ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (hw : ∀ n : ℤ, wpL (F (L n)) = single (ε * n + k) (lam * ε * γ ^ n)) :
    ∃ (μ : ℂ) (e : ℤ), μ ≠ 0 ∧ (∀ m : ℤ, F (I m) = single (true, ε * m + e) (μ * γ ^ m)) ∧
      (∀ m M : ℤ, ((m:ℂ) + a) * (A (I m)) (true, M) =
        if M = ε * m + (k + e) then lam * ε * μ * γ ^ m * (((ε * m + e + k : ℤ) : ℂ) + a) else 0) ∧
      (∀ m : ℤ, (m:ℂ) + a ≠ 0 → wpL (A (I m)) = 0) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h' := qaut_symm a 1 A F h
  have coef := qautI_coef a 1 HQ A F h lam γ k ε hw
  set Q : ℤ → (ℤ →₀ ℂ) := fun m => ipL (F (I m))
  -- (1) `γ^{N-m} Q_m(εm+i) = Q_N(εN+i)` when `εN+i+k+a ≠ 0`
  have rel : ∀ m N i : ℤ, ((ε * N + i + k : ℤ) : ℂ) + a ≠ 0 →
      γ ^ (N - m) * Q m (ε * m + i) = Q N (ε * N + i) := by
    intro m N i hM
    have c1 := coef (N - m) m (ε * N + i + k)
    have c2 := coef 0 N (ε * N + i + k)
    rw [show N - m + m = N by ring, show ε * N + i + k - (ε * (N - m) + k) = ε * m + i by ring] at c1
    rw [show (0:ℤ) + N = N by ring, zpow_zero, mul_zero, zero_add, show ε * N + i + k - k = ε * N + i by ring] at c2
    have hX : lam * ε * (-((ε * N + i + k : ℤ) : ℂ) - a) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hl hεne) ?_
      intro h0; apply hM; linear_combination -h0
    apply mul_left_cancel₀ hX
    push_cast at c1 c2 hM ⊢
    linear_combination c2 - c1
  -- (2) `Q_m(εm+i) = γ^m Q_0(i)`
  have hQ : ∀ m i : ℤ, Q m (ε * m + i) = γ ^ m * Q 0 i := by
    intro m i
    obtain ⟨N, hN⟩ : ∃ N : ℤ, ((ε * N + i + k : ℤ) : ℂ) + a ≠ 0 := by
      by_cases h0 : ((ε * 0 + i + k : ℤ) : ℂ) + a = 0
      · refine ⟨1, fun h1 => hεne ?_⟩; push_cast at h0 h1; linear_combination h1 - h0
      · exact ⟨0, h0⟩
    have r1 := rel m N i hN
    have r2 := rel 0 N i hN
    simp only [mul_zero, zero_add, sub_zero] at r2
    have : γ ^ (N - m) * Q m (ε * m + i) = γ ^ N * Q 0 i := r1.trans r2.symm
    have hg : γ ^ (N - m) * γ ^ m = γ ^ N := by rw [← zpow_add₀ hγ]; ring_nf
    apply mul_left_cancel₀ (zpow_ne_zero (N - m) hγ)
    rw [this, ← hg]; ring
  -- (3) `F(Rη) = (Q₀·φ(R))η`
  have FIQ : ∀ m : ℤ, F (I m) = eta (γ ^ m • shiftL (ε * m) (Q 0)) := by
    intro m
    rw [FI_eta a 1 HQ A F h m]; congr 1; ext j
    rw [Finsupp.smul_apply, shiftL_apply, smul_eq_mul, show ipL (F (I m)) j = Q m j from rfl,
      show j = ε * m + (j - ε * m) by ring, hQ, show ε * m + (j - ε * m) - ε * m = j - ε * m by ring]
  have Feta : ∀ R, F (eta R) = eta (lmul (Q 0) (phiE ε γ R)) := by
    intro R
    induction R using Finsupp.induction_linear with
    | zero => simp [lmul_zero_right]
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, lmul_add_right, map_add]
    | single N c =>
      rw [show single N c = c • single N (1:ℂ) by simp, map_smul, map_smul, map_smul,
        lmul_smul_right, map_smul, lmul_phi_single, ← FIQ, show eta (single N 1) = I N by simp [I]]
  -- (4) `Q₀` is a unit
  set R0 := ipL (F.symm (eta (single 0 1)))
  have hR0 : F.symm (eta (single 0 1)) = eta R0 := by
    conv_lhs => rw [decompL (F.symm (eta (single 0 1)))]
    rw [F_eta a 1 HQ A.symm F.symm h', map_zero, zero_add]
  have hunit : lmul (Q 0) (phiE ε γ R0) = single 0 1 := by
    apply eta_injective; rw [← Feta, ← hR0, LinearEquiv.apply_symm_apply]
  obtain ⟨e, μ, hμ, hQ0⟩ := unit_monomial (Q 0) _ hunit
  have FI : ∀ m : ℤ, F (I m) = single (true, ε * m + e) (μ * γ ^ m) := by
    intro m; rw [FIQ, hQ0, shiftL_single, smul_single, smul_eq_mul, eta_single, add_comm e, mul_comm (γ ^ m) μ]
  refine ⟨μ, e, hμ, FI, fun m M => ?_, fun m hm => ?_⟩
  · -- (6) the action of `𝖠` on `I`
    have c := coef 0 m M
    simp only [show (0:ℤ) + m = m by ring, zpow_zero, Int.cast_zero, mul_zero, add_zero, mul_one, zero_add] at c
    simp only [ipL_apply, FI m, single_apply, Prod.mk.injEq, true_and] at c
    by_cases hM : M = ε * m + (k + e)
    · subst hM
      rw [if_pos (show ε * m + e = ε * m + (k + e) - k by ring)] at c
      rw [if_pos rfl]
      push_cast at c ⊢; linear_combination -c
    · rw [if_neg (by intro h0; apply hM; linear_combination -h0), mul_zero] at c
      rw [if_neg hM]
      linear_combination -c
  · have := qautI a 1 HQ A F h lam γ k ε hw 0 m
    simp only [show (0:ℤ) + m = m by ring, Int.cast_zero, mul_zero, add_zero, zero_add] at this
    have h2 := congrArg wpL this
    rw [map_smul, map_smul, FI_eta a 1 HQ A F h, br_x_eta, (inI_iff _).1 (DI_br_wI a 1 _ _),
      smul_zero] at h2
    exact (smul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hm)

end Wab
