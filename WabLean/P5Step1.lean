/-
  PART 5, §2: Theorem thm:LieQAut, necessity — step (1): every quasi-automorphism `(𝖠,F)` of
  `W(a,b)` satisfies `F(I) ⊆ I` (and, applied to `(𝖠⁻¹,F⁻¹)`, `F(I) = I`).
  The cited Theorem thm:LieQDer enters through its consequences `HQDerG`.
-/
import WabLean.P5Witt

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

/-- Consequences of the cited Theorem thm:LieQDer ([kks26, Thm 23]) for the second component `G` of
a quasi-derivation `(D,G)` of `W(a,b)`, `G = ad(p+kη) + νD_I + O + R'_v + R_{Kη} + Ξ`:
`G(I) ⊆ I`; `G` induces `ad p + R_v` on `Witt`; for `b ∉ {0,1}` no exceptional map acts on `I`, so
`G(Qη) = (-pD_a(Q) - bD_0(p)Q + νQ - bvQ)η`. -/
def HQDerG (a b : ℂ) : Prop :=
  ∀ D G : W →ₗ[ℂ] W, IsQDer a b D G →
    (∀ Q, DI (G (eta Q)) = G (eta Q)) ∧ ∃ p v : ℤ →₀ ℂ, (∀ P, wpL (G (witt P)) = wb p P + lmul v P) ∧
      (b ≠ 0 → b ≠ 1 → ∃ ν : ℂ, ∀ Q, G (eta Q) =
        eta (- lmul p (DL a Q) - b • lmul (DL 0 p) Q + ν • Q - b • lmul v Q))

/-! ### Witt parts -/

lemma inI_iff (x : W) : DI x = x ↔ wpL x = 0 := by
  constructor
  · intro h; exact wpL_of_I x h
  · intro h; rw [decompL x, h, map_zero, zero_add, DI_eta]

/-- the Witt part of a bracket depends only on the Witt parts -/
lemma wpL_br (a b : ℂ) (x y : W) : wpL (br a b x y) = wb (wpL x) (wpL y) := by
  conv_lhs => rw [decompL x, decompL y]
  simp only [map_add, LinearMap.add_apply, br_witt_witt, br_II, add_zero, wpL_witt]
  rw [show wpL (br a b (witt (wpL x)) (eta (ipL y))) = 0 from (inI_iff _).1 (DI_br_wI a b _ _),
    show wpL (br a b (eta (ipL x)) (witt (wpL y))) = 0 from (inI_iff _).1 (DI_br_Iw a b _ _)]
  simp

lemma br_witt_eta_coef (a b : ℂ) (X : ℤ →₀ ℂ) (m M : ℤ) :
    (br a b (witt X) (eta (single m 1))) (true, M) = -(((m:ℂ) + a + b * ((M - m : ℤ) : ℂ))) * X (M - m) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single n c =>
    simp [brB, single_apply]
    split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring1) | simp_all | ring1

/-! ### Step (1): `Ḡ² = 0` implies `Ḡ = 0` -/

/-- the operator `ad p + R_v` of the Witt algebra -/
lemma adR_apply (p v Y : ℤ →₀ ℂ) :
    wb p Y + lmul v Y = lmul (DL 0 p + v) Y - lmul p (DL 0 Y) := by
  have : wb p Y = lmul (DL 0 p) Y - lmul p (DL 0 Y) := by
    apply witt_injective
    rw [← br_witt_witt 0 0]
    induction p using Finsupp.induction_linear with
    | zero => simp [lmul_zero_left]
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, lmul_add_left, map_sub]; abel
    | single i c =>
      induction Y using Finsupp.induction_linear with
      | zero => simp [lmul_zero_right]
      | add f g hf hg => simp only [map_add, hf, hg, lmul_add_right, map_sub]; abel
      | single j d =>
        rw [DL_single, DL_single, lmul_single_single, lmul_single_single]
        simp [brB, map_sub]
        rw [smul_sub, smul_single, smul_single, smul_eq_mul, smul_eq_mul]
        congr 2 <;> ring
  rw [this, lmul_add_left]; abel

/-- Step (1), the polynomial argument: if `Ḡ = ad p + R_v` satisfies `Ḡ² = 0`, then `p = v = 0`. -/
theorem adR_sq_zero (p v : ℤ →₀ ℂ)
    (h : ∀ Y, wb p (wb p Y + lmul v Y) + lmul v (wb p Y + lmul v Y) = 0) : p = 0 ∧ v = 0 := by
  by_contra hne
  have hpv : p + (single 0 0) ≠ 0 ∨ v ≠ 0 := by
    by_cases hp : p = 0
    · right; intro hv; exact hne ⟨hp, hv⟩
    · left; simpa using hp
  -- `N` = the largest index with `p_N ≠ 0` or `v_N ≠ 0`
  set S := p.support ∪ v.support
  have hS : S.Nonempty := by
    rcases hpv with h' | h'
    · simp only [single_zero, add_zero] at h'
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h'; exact ⟨i, Finset.mem_union_left _ hi⟩
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h'; exact ⟨i, Finset.mem_union_right _ hi⟩
  set N := S.max' hS
  have hNmem : p N ≠ 0 ∨ v N ≠ 0 := by
    have := S.max'_mem hS
    rcases Finset.mem_union.1 this with h' | h'
    · left; exact Finsupp.mem_support_iff.1 h'
    · right; exact Finsupp.mem_support_iff.1 h'
  have hpN : ∀ j, p j ≠ 0 → j ≤ N := fun j hj => S.le_max' j (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hj))
  have hvN : ∀ j, v j ≠ 0 → j ≤ N := fun j hj => S.le_max' j (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hj))
  have hRN : ∀ j, (DL 0 p + v) j ≠ 0 → j ≤ N := by
    intro j hj
    by_cases hp : p j = 0
    · apply hvN; intro hv; apply hj; simp [DL_apply, hp, hv]
    · exact hpN j hp
  -- `c(d) = (N - d)p_N + v_N`
  set c : ℤ → ℂ := fun d => ((N:ℂ) - d) * p N + v N
  -- top coefficient of `Ḡ(Y)` for `Y` bounded by `d`
  have top : ∀ (Y : ℤ →₀ ℂ) (d : ℤ), (∀ j, Y j ≠ 0 → j ≤ d) →
      (wb p Y + lmul v Y) (N + d) = c d * Y d ∧ ∀ M, N + d < M → (wb p Y + lmul v Y) M = 0 := by
    intro Y d hY
    rw [adR_apply]
    have t1 := lmul_top_le (DL 0 p + v) Y N d hRN hY
    have t2 := lmul_top_le p (DL 0 Y) N d hpN (fun j hj => hY j (DL_supp 0 Y j hj))
    constructor
    · rw [Finsupp.sub_apply, t1.1, t2.1, DL_apply, Finsupp.add_apply, DL_apply]
      simp only [c]; ring
    · intro M hM; rw [Finsupp.sub_apply, t1.2 M hM, t2.2 M hM, sub_zero]
  have key : ∀ n : ℤ, c (N + n) * c n = 0 := by
    intro n
    have hY0 : ∀ j, (single n (1:ℂ)) j ≠ 0 → j ≤ n := by
      intro j hj; rw [single_apply] at hj; split_ifs at hj with h'; omega; simp at hj
    have T0 := top (single n 1) n hY0
    have hY1 : ∀ j, (wb p (single n 1) + lmul v (single n 1)) j ≠ 0 → j ≤ N + n := by
      intro j hj; by_contra hc; push Not at hc; exact hj (T0.2 j hc)
    have T1 := top _ (N + n) hY1
    rw [T0.1, single_eq_same, mul_one, show N + (N + n) = 2 * N + n by ring] at T1
    have := h (single n 1)
    have := congrArg (fun Y : ℤ →₀ ℂ => Y (2 * N + n)) this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    rw [T1.1] at this; exact this
  -- choose `n` with `c(N+n) c(n) ≠ 0`
  rcases hNmem with hp | hv
  · -- `c` is a non-constant linear function: at most one root
    have root : ∀ d d' : ℤ, c d = 0 → c d' = 0 → d = d' := by
      intro d d' h1 h2
      simp only [c] at h1 h2
      have : ((d':ℂ) - d) * p N = 0 := by linear_combination h1 - h2
      have := (mul_eq_zero.1 this).resolve_right hp
      exact (Int.cast_injective (sub_eq_zero.1 this)).symm
    have k0 := key 0; have k1 := key 1; have k2 := key 2
    rcases mul_eq_zero.1 k0 with a0 | a0 <;> rcases mul_eq_zero.1 k1 with a1 | a1 <;>
      rcases mul_eq_zero.1 k2 with a2 | a2 <;>
      first
      | (have := root _ _ a0 a1; omega)
      | (have := root _ _ a0 a2; omega)
      | (have := root _ _ a1 a2; omega)
  · -- `p_N = 0`: `c ≡ v_N ≠ 0`
    by_cases hp : p N = 0
    · have := key 0; simp only [c, hp, mul_zero, zero_add] at this
      exact hv (mul_self_eq_zero.1 this)
    · have root : ∀ d d' : ℤ, c d = 0 → c d' = 0 → d = d' := by
        intro d d' h1 h2
        simp only [c] at h1 h2
        have : ((d':ℂ) - d) * p N = 0 := by linear_combination h1 - h2
        have := (mul_eq_zero.1 this).resolve_right hp
        exact (Int.cast_injective (sub_eq_zero.1 this)).symm
      have k0 := key 0; have k1 := key 1; have k2 := key 2
      rcases mul_eq_zero.1 k0 with a0 | a0 <;> rcases mul_eq_zero.1 k1 with a1 | a1 <;>
        rcases mul_eq_zero.1 k2 with a2 | a2 <;>
        first
        | (have := root _ _ a0 a1; omega)
        | (have := root _ _ a0 a2; omega)
        | (have := root _ _ a1 a2; omega)

/-! ### Conjugation (Lemma lem:conj (A)) for `W(a,b)` -/

lemma qaut_symm (a b : ℂ) (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) :
    ∀ x y, A.symm (br a b x y) = br a b (F.symm x) (F.symm y) := by
  intro x y; apply A.injective
  rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem conj_qder_W (a b : ℂ) (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br a b x y) = br a b (F x) (F y))
    (D G : W →ₗ[ℂ] W) (hDG : IsQDer a b D G) :
    IsQDer a b (A.toLinearMap ∘ₗ D ∘ₗ A.symm.toLinearMap) (F.toLinearMap ∘ₗ G ∘ₗ F.symm.toLinearMap) := by
  intro x y
  obtain ⟨x0, rfl⟩ := F.surjective x
  obtain ⟨y0, rfl⟩ := F.surjective y
  have e : A.symm (br a b (F x0) (F y0)) = br a b x0 y0 := by rw [← h, LinearEquiv.symm_apply_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, e]
  rw [hDG, map_add, h, h]

lemma isQDer_ad (a b : ℂ) (z : W) : IsQDer a b (br a b z) (br a b z) := der_ad a b z

lemma ad_I_sq (a b : ℂ) (i : ℤ) (x : W) : br a b (I i) (br a b (I i) x) = 0 := by
  have : I i = eta (single i 1) := by simp [I]
  rw [this]
  have hI : DI (br a b (eta (single i 1)) x) = br a b (eta (single i 1)) x := by
    rw [decompL x, map_add, map_add, br_II, map_zero, add_zero, add_zero, DI_br_Iw]
  rw [← hI, DI_eq_eta, br_II]

/-! ### Step (1): `F(I_N) ∈ I` -/

/-- the images of `ad(I_i)` are mapped into `I` by `F`. -/
lemma F_adI (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (i n : ℤ) :
    ((i:ℂ) + a + b * n) • wpL (F (I (n + i))) = 0 := by
  set G : W →ₗ[ℂ] W := F.toLinearMap ∘ₗ br a b (I i) ∘ₗ F.symm.toLinearMap
  obtain ⟨hGI, p, v, hGw, -⟩ := HQ _ G (conj_qder_W a b A F h _ _ (isQDer_ad a b (I i)))
  have hG2 : ∀ x, G (G x) = 0 := by
    intro x; simp [G, LinearEquiv.symm_apply_apply, ad_I_sq]
  -- `Ḡ² = 0`
  have hbar : ∀ Y, wb p (wb p Y + lmul v Y) + lmul v (wb p Y + lmul v Y) = 0 := by
    intro Y
    have e1 : ∀ x, wpL (G x) = wb p (wpL x) + lmul v (wpL x) := by
      intro x
      conv_lhs => rw [decompL x]
      rw [map_add, map_add, hGw, (inI_iff _).1 (hGI _), add_zero]
    have := e1 (G (witt Y))
    rw [hG2, map_zero, e1, wpL_witt] at this
    exact this.symm
  obtain ⟨rfl, rfl⟩ := adR_sq_zero p v hbar
  have := hGw (wpL (F (L n)))
  simp only [map_zero, LinearMap.zero_apply, lmul_zero_left, add_zero] at this
  -- `G(F(L_n)) = F([I_i, L_n]) = (i+a+bn) F(I_{n+i})`
  have hGL : G (F (L n)) = ((i:ℂ) + a + b * n) • F (I (n + i)) := by
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [show br a b (I i) (L n) = ((i:ℂ) + a + b * n) • I (n + i) by
      simp [I, L, brB, smul_single]; rw [add_comm i n], map_smul]
  have e1 : wpL (G (F (L n))) = wpL (G (witt (wpL (F (L n))))) := by
    conv_lhs => rw [decompL (F (L n))]
    rw [map_add, map_add, (inI_iff _).1 (hGI _), add_zero]
  rw [← map_smul, ← hGL, e1, this]

/-- Step (1), non-exceptional indices: `F(I_N) ∈ I` unless `b = 1` and `N + a = 0`. -/
theorem F_I_gen (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (N : ℤ) (hN : b ≠ 1 ∨ (N:ℂ) + a ≠ 0) :
    wpL (F (I N)) = 0 := by
  by_cases h0 : (N:ℂ) + a = 0
  · have hb : b ≠ 1 := hN.resolve_right (not_not.2 h0)
    have := F_adI a b HQ A F h (N - 1) 1
    rw [show (1:ℤ) + (N - 1) = N by ring] at this
    refine (smul_eq_zero.1 this).resolve_left ?_
    push_cast; intro h1; apply hb; linear_combination h1 - h0
  · have := F_adI a b HQ A F h N 0
    rw [show (0:ℤ) + N = N by ring] at this
    refine (smul_eq_zero.1 this).resolve_left ?_
    push_cast; simpa using h0

/-- Step (1): `F(I) ⊆ I` for every quasi-automorphism (including the exceptional case
`b = 1`, `a ∈ ℤ`). -/
theorem F_I (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (N : ℤ) : wpL (F (I N)) = 0 := by
  by_cases hN : b ≠ 1 ∨ (N:ℂ) + a ≠ 0
  · exact F_I_gen a b HQ A F h N hN
  push Not at hN
  obtain ⟨rfl, haN⟩ := hN
  -- exceptional case: `b = 1`, `a = -N`
  by_contra hX
  set X := wpL (F (I N))
  have h' := qaut_symm a 1 A F h
  -- `F⁻¹(I_m) ∈ I` for `m ≠ N`
  have hinv : ∀ m : ℤ, m ≠ N → wpL (F.symm (I m)) = 0 := by
    intro m hm
    refine F_I_gen a 1 HQ A.symm F.symm h' m (Or.inr ?_)
    intro h0; apply hm; exact Int.cast_injective (show (m:ℂ) = N by linear_combination h0 - haN)
  -- `F(I_j) ∈ I` for `j ≠ N`
  have hFI : ∀ j : ℤ, j ≠ N → wpL (F (I j)) = 0 := by
    intro j hj
    refine F_I_gen a 1 HQ A F h j (Or.inr ?_)
    intro h0; apply hj; exact Int.cast_injective (show (j:ℂ) = N by linear_combination h0 - haN)
  -- `F(Qη) ∈ I` whenever `Q_N = 0`
  have hF0 : ∀ Q : ℤ →₀ ℂ, Q N = 0 → wpL (F (eta Q)) = 0 := by
    intro Q hQ
    have e : eta Q = ∑ j ∈ Q.support, Q j • I j := by
      conv_lhs => rw [← Finsupp.sum_single Q]
      rw [Finsupp.sum, map_sum]; simp [I, smul_single]
    rw [e, map_sum, map_sum]
    apply Finset.sum_eq_zero; intro j hj
    rw [map_smul, map_smul, hFI j (by rintro rfl; exact (Finsupp.mem_support_iff.1 hj) hQ), smul_zero]
  -- for `m ≠ N`: `I_m = F(R₀η)` with `R₀(N) = 0`, hence `[F(I_N), I_m] = 0`
  have comm : ∀ m : ℤ, m ≠ N → br a 1 (F (I N)) (I m) = 0 := by
    intro m hm
    set R := ipL (F.symm (I m))
    have hR : F.symm (I m) = eta R := by
      conv_lhs => rw [decompL (F.symm (I m))]
      rw [hinv m hm, map_zero, zero_add]
    have hIm : I m = F (eta R) := by rw [← hR, LinearEquiv.apply_symm_apply]
    set R0 := R - single N (R N)
    have hR0N : R0 N = 0 := by simp [R0]
    have eR : eta R = eta R0 + (R N) • I N := by simp [R0, I, map_sub, smul_single]
    have hRN : R N = 0 := by
      have := congrArg wpL hIm
      rw [eR, map_add, map_add, hF0 R0 hR0N, map_smul, map_smul, zero_add] at this
      have h0 : wpL (I m) = 0 := by rw [show I m = eta (single m 1) by simp [I], wpL_eta]
      rw [h0] at this
      exact (smul_eq_zero.1 this.symm).resolve_right hX
    rw [eR, hRN, zero_smul, add_zero] at hIm
    rw [hIm, ← h, show I N = eta (single N 1) by simp [I], br_II, map_zero]
  -- the Witt part `X` of `F(I_N)` cannot commute with all `I_m`, `m ≠ N`
  obtain ⟨hXt, -⟩ := dtop_spec X hX
  set n0 := dtop X
  set m := N + 1 + (n0.natAbs : ℤ)
  have hm : m ≠ N := by simp only [m]; omega
  have hc := congrArg (fun z : W => z (true, n0 + m)) (comm m hm)
  rw [decompL (F (I N))] at hc
  simp only [map_add, LinearMap.add_apply, show I m = eta (single m 1) by simp [I], br_II, add_zero,
    Finsupp.coe_zero, Pi.zero_apply] at hc
  rw [br_witt_eta_coef] at hc
  rw [show n0 + m - m = n0 by ring] at hc
  have hpos : ((m:ℂ) + a + 1 * ((n0 + m - m : ℤ) : ℂ)) ≠ 0 := by
    rw [show n0 + m - m = n0 by ring, show a = -(N:ℂ) by linear_combination haN]
    have : (0:ℤ) < m - N + n0 := by simp only [m]; omega
    intro h0; apply (ne_of_gt this)
    exact_mod_cast (show ((m - N + n0 : ℤ) : ℂ) = 0 by push_cast; linear_combination h0)
  exact mul_ne_zero (neg_ne_zero.2 hpos) hXt (by simpa [single_eq_same] using hc)

end Wab
