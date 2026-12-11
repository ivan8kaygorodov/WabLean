/-
  PART 5, §2: Theorem thm:LieQAut, necessity — step (3), case `b = 0` (twist (T2)).
-/
import WabLean.P5LieQAut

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

lemma FI_eta (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (m : ℤ) : F (I m) = eta (ipL (F (I m))) := by
  conv_lhs => rw [decompL (F (I m))]
  rw [F_I a b HQ A F h m, map_zero, zero_add]

/-- `𝖠⁻¹(I) ⊆ I` for `b ≠ 1` -/
lemma Ainv_eta (a b : ℂ) (hb : b ≠ 1) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (Q : ℤ →₀ ℂ) : wpL (A.symm (eta Q)) = 0 := by
  rw [eta_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero; intro j _
  rw [map_smul, map_smul, Ainv_I a b HQ A F h j (Or.inl hb), smul_zero]

lemma lmul_phi_single (H : ℤ →₀ ℂ) (ε : ℤ) (γ : ℂ) (N : ℤ) :
    lmul H (phiE ε γ (single N 1)) = γ ^ N • shiftL (ε * N) H := by
  rw [phiE_single, one_mul]; ext M
  rw [lmul_comm, lmul_single_left, Finsupp.smul_apply, shiftL_apply, smul_eq_mul]

/-- Step (3), case `b = 0`: `𝖠(I_N) = λεμγ^NI_{εN+k+e}` and `(j+a)F(I_m)_j = (m+a)μγ^m[j = εm+e]`. -/
theorem step3_T2 (a : ℂ) (HQ : HQDerG a 0) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a 0 x y) = br a 0 (F x) (F y)) (lam γ : ℂ) (k ε : ℤ) (hl : lam ≠ 0)
    (hγ : γ ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (hw : ∀ n : ℤ, wpL (F (L n)) = single (ε * n + k) (lam * ε * γ ^ n)) :
    ∃ (μ : ℂ) (e : ℤ), μ ≠ 0 ∧
      (∀ N : ℤ, A (I N) = single (true, ε * N + (k + e)) (lam * ε * μ * γ ^ N)) ∧
      (∀ m j : ℤ, ((j:ℂ) + a) * (F (I m)) (true, j) = if j = ε * m + e then ((m:ℂ) + a) * μ * γ ^ m else 0) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have coef := qautI_coef a 0 HQ A F h lam γ k ε hw
  simp only [zero_mul, add_zero] at coef
  set Q : ℤ → (ℤ →₀ ℂ) := fun m => ipL (F (I m))
  -- `m0` with `m0 + a ≠ 0`
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℤ, (m0:ℂ) + a ≠ 0 := by
    by_cases h0 : ((0:ℤ):ℂ) + a = 0
    · exact ⟨1, by push_cast at h0 ⊢; intro h1; exact one_ne_zero (by linear_combination h1 - h0 : (1:ℂ) = 0)⟩
    · exact ⟨0, h0⟩
  -- (1) `𝖠(I_N) ∈ I`
  have AIw : ∀ N : ℤ, wpL (A (I N)) = 0 := by
    intro N
    have := qautI a 0 HQ A F h lam γ k ε hw (N - m0) m0
    rw [show N - m0 + m0 = N by ring, zero_mul, add_zero] at this
    have h2 := congrArg wpL this
    rw [map_smul, map_smul, FI_eta a 0 HQ A F h, br_x_eta, (inI_iff _).1 (DI_br_wI a 0 _ _),
      smul_zero] at h2
    exact (smul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hm0)
  -- (2) the shift relation
  have shift : ∀ m n M : ℤ, (m:ℂ) + a ≠ 0 →
      (A (I (n + m))) (true, M) = γ ^ n * (A (I m)) (true, M - ε * n) := by
    intro m n M hm
    have c1 := coef n m M
    have c2 := coef 0 m (M - ε * n)
    rw [show (0:ℤ) + m = m by ring, zpow_zero, mul_zero, zero_add,
      show M - ε * n - k = M - (ε * n + k) by ring] at c2
    apply mul_left_cancel₀ (neg_ne_zero.2 hm)
    linear_combination c1 - γ ^ n * c2
  -- (3) `𝖠(I_N) = γ^N T_{εN}(H)`
  set H : ℤ →₀ ℂ := γ ^ (-m0) • shiftL (-(ε * m0)) (ipL (A (I m0)))
  have AIH : ∀ N : ℤ, A (I N) = eta (γ ^ N • shiftL (ε * N) H) := by
    intro N
    ext ⟨t, M⟩; rcases t with _ | _
    · have := congrArg (fun z : ℤ →₀ ℂ => z M) (AIw N)
      simp only [wpL_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      rw [this, eta_apply_false]
    · rw [eta_apply_true]
      have := shift m0 (N - m0) M hm0
      rw [show N - m0 + m0 = N by ring] at this
      rw [this]
      simp only [H, Finsupp.smul_apply, shiftL_apply, smul_eq_mul, ipL_apply]
      rw [show M - ε * N - -(ε * m0) = M - ε * (N - m0) by ring, ← mul_assoc, ← zpow_add₀ hγ,
        show N + -m0 = N - m0 by ring]
  -- (4) `𝖠(Rη) = (H·φ(R))η`
  have Aeta : ∀ R, A (eta R) = eta (lmul H (phiE ε γ R)) := by
    intro R
    induction R using Finsupp.induction_linear with
    | zero => simp [lmul_zero_right]
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, lmul_add_right, map_add]
    | single N c =>
      rw [show single N c = c • single N (1:ℂ) by simp, map_smul, map_smul, map_smul,
        lmul_smul_right, map_smul, lmul_phi_single, ← AIH, show eta (single N 1) = I N by simp [I]]
  -- (5) `H` is a unit
  set R0 := ipL (A.symm (eta (single 0 1)))
  have hR0 : A.symm (eta (single 0 1)) = eta R0 := by
    conv_lhs => rw [decompL (A.symm (eta (single 0 1)))]
    rw [Ainv_eta a 0 zero_ne_one HQ A F h, map_zero, zero_add]
  have hunit : lmul H (phiE ε γ R0) = single 0 1 := by
    apply eta_injective; rw [← Aeta, ← hR0, LinearEquiv.apply_symm_apply]
  obtain ⟨j0, c0, hc0, hH⟩ := unit_monomial H _ hunit
  set μ := c0 / (lam * ε)
  have hμ : μ ≠ 0 := div_ne_zero hc0 (mul_ne_zero hl hεne)
  have AIf : ∀ N : ℤ, A (I N) = single (true, ε * N + (k + (j0 - k))) (lam * ε * μ * γ ^ N) := by
    intro N
    rw [AIH, hH, shiftL_single, smul_single, smul_eq_mul, show k + (j0 - k) = j0 by ring]
    simp only [μ]; rw [eta_single, add_comm j0]; congr 1; field_simp
  refine ⟨μ, j0 - k, hμ, AIf, fun m j => ?_⟩
  -- (7) the action of `F` on `I`
  have c := coef 0 m (j + k)
  rw [show (0:ℤ) + m = m by ring, zpow_zero, mul_zero, zero_add, show j + k - k = j by ring, AIf,
    single_apply] at c
  have hFI := FI_eta a 0 HQ A F h m
  rw [show (F (I m)) (true, j) = ipL (F (I m)) j by rw [ipL_apply]]
  by_cases hj : j = ε * m + (j0 - k)
  · subst hj
    rw [if_pos (by congr 1; ring)] at c
    rw [if_pos rfl]
    apply mul_left_cancel₀ (mul_ne_zero hl hεne)
    linear_combination c
  · rw [if_neg (by intro h0; injection h0 with _ h0; apply hj; linear_combination -h0)] at c
    rw [if_neg hj]
    have := (mul_eq_zero.1 (by linear_combination c : lam * ε * (((j:ℂ) + a) * ipL (F (I m)) j) = 0)).resolve_left
      (mul_ne_zero hl hεne)
    linear_combination this

end Wab
