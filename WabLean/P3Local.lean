/-
  PART 3, §6: local derivations of W(a,-1).
  * the operator `M_c(P)k` (Laurent polynomials), `φ_γ`-equivariance (Lemma lem:Mprop (C));
  * a Laurent polynomial in `γ` vanishing on `ℂ*` is zero;
  * Lemma lem:chain (the Vandermonde step is done by a dual-functional argument);
  * Lemma lem:localinner;
  * Lemma lem:separation and Corollary cor:scalar for b = -1;
  * Theorem thm:LieLocDer for W(a,-1) (given Theorem thm:LieDer as hypothesis).
-/
import WabLean.P2Local
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-! ### The operator `M_c(P)k` -/

noncomputable def ipL : W →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lcomapDomain (fun j => (true, j)) (by intro u v h; simpa using h)

/-- `MopB c P k = M_c(P)k` (`b = -1`, `a = c`): the `I`-part of `[kη, P]` in `W(c,-1)`. -/
noncomputable def MopB (c : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  (((br c (-1)).compl₁₂ eta witt).compr₂ ipL).flip

lemma MopB_apply (c : ℂ) (P k : ℤ →₀ ℂ) (N : ℤ) :
    MopB c P k N = (br c (-1) (eta k) (witt P)) (true, N) := by
  simp [MopB, ipL, Finsupp.lcomapDomain, Finsupp.comapDomain_apply]

lemma MopB_coef (c : ℂ) (P k : ℤ →₀ ℂ) (N : ℤ) :
    MopB c P k N = P.sum (fun j x => x * ((((N - j : ℤ) : ℂ) + c + (-1) * j) * k (N - j))) := by
  rw [MopB_apply, br_eta_witt]

lemma br_eq_eta (c : ℂ) (P k : ℤ →₀ ℂ) : br c (-1) (eta k) (witt P) = eta (MopB c P k) := by
  ext ⟨t, N⟩; rcases t with _ | _
  · rw [br_eta_witt_false, eta_apply_false]
  · rw [eta_apply_true, MopB_apply]

lemma MopB_single (c : ℂ) (j l : ℤ) (x y : ℂ) :
    MopB c (single j x) (single l y) = single (l + j) (x * y * ((l:ℂ) + c - j)) := by
  ext N; rw [MopB_apply]; simp [brB, single_apply]
  split_ifs <;> first | ring | (exfalso; omega) | simp_all

/-! ### `φ_γ(t^j) = γ^j t^j` and equivariance -/

noncomputable def phiL (γ : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun j => single j (γ ^ j))

lemma phiL_single (γ : ℂ) (j : ℤ) (x : ℂ) : phiL γ (single j x) = single j (x * γ ^ j) := by
  simp [phiL, linearCombination_single, smul_single]

lemma phiL_apply (γ : ℂ) (y : ℤ →₀ ℂ) (j : ℤ) : phiL γ y j = γ ^ j * y j := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]; ring
  | single l x => rw [phiL_single]; simp [single_apply]; split_ifs <;> simp_all; ring

/-- Lemma lem:Mprop (C): `φ_γ(M_c(P)k) = M_c(φ_γP)(φ_γk)`. -/
lemma MopB_phi (c γ : ℂ) (hγ : γ ≠ 0) (P k : ℤ →₀ ℂ) :
    MopB c (phiL γ P) (phiL γ k) = phiL γ (MopB c P k) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single j x =>
    induction k using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single l y =>
      rw [phiL_single, phiL_single, MopB_single, MopB_single, phiL_single, zpow_add₀ hγ]; ring_nf

/-- `M_c(t^i Q)k = t^i M_{c-i}(Q)k` (Lemma lem:Mprop (A), Laurent form). -/
lemma MopB_shift (c : ℂ) (i : ℤ) (Q k : ℤ →₀ ℂ) :
    MopB c (shiftL i Q) k = shiftL i (MopB (c - i) Q k) := by
  induction Q using Finsupp.induction_linear with
  | zero => simp [shiftL]
  | add f g hf hg =>
    simp only [shiftL, Finsupp.mapDomain_add, map_add, LinearMap.add_apply] at hf hg ⊢; rw [hf, hg]
  | single j x =>
    induction k using Finsupp.induction_linear with
    | zero => simp [shiftL]
    | add f g hf hg => simp only [map_add]; rw [hf, hg]; simp [shiftL, Finsupp.mapDomain_add]
    | single l y =>
      have e : shiftL i (single j x) = single (j + i) x := by simp [shiftL, Finsupp.mapDomain_single]
      rw [e, MopB_single, MopB_single]
      simp only [shiftL, Finsupp.mapDomain_single]
      rw [show l + (j + i) = l + j + i by ring]; congr 1; push_cast; ring

/-! ### A Laurent polynomial in `γ` vanishing on `ℂ*` is zero -/

theorem laurent_vanish (y : ℤ →₀ ℂ) (h : ∀ γ : ℂ, γ ≠ 0 → y.sum (fun l x => x * γ ^ l) = 0) :
    y = 0 := by
  by_contra hy
  have hne : y.support.Nonempty := Finsupp.support_nonempty_iff.2 hy
  set m := y.support.min' hne
  set p : Polynomial ℂ := ∑ l ∈ y.support, Polynomial.C (y l) * Polynomial.X ^ (l - m).toNat
  have hroot : ∀ γ : ℂ, γ ≠ 0 → p.IsRoot γ := by
    intro γ hγ
    have hsum := h γ hγ
    rw [Finsupp.sum] at hsum
    simp only [Polynomial.IsRoot, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have : ∀ l ∈ y.support, y l * γ ^ (l - m).toNat = γ ^ (-m) * (y l * γ ^ l) := by
      intro l hl
      have hlm : m ≤ l := y.support.min'_le l hl
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ hγ, zpow_neg]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hsum, mul_zero]
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := {x : ℂ | x ≠ 0})
    · intro x hx; exact hroot x hx
    · exact (Set.finite_singleton (0:ℂ)).infinite_compl
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff 0) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m] at hc
  · simp at hc
    exact (by simpa using y.support.min'_mem hne : y m ≠ 0) hc
  · intro l hl hlm
    have : m ≤ l := y.support.min'_le l hl
    rw [if_neg]; omega
  · intro h; exact absurd (y.support.min'_mem hne) h

/-! ### Lemma lem:chain -/

lemma phi_sum (γ : ℂ) (y : ℤ →₀ ℂ) : phiL γ y = y.sum (fun l x => (x * γ ^ l) • single l (1:ℂ)) := by
  ext j; rw [phiL_apply]
  simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp; ring
  · intro b _ hb; simp [hb, Ne.symm hb]
  · intro hj; simp at hj; simp [hj]

/-- Lemma lem:chain with `i = 0`. -/
theorem chain0 (c : ℂ) (n : ℤ) (hn : n ≠ 0) (y : ℤ →₀ ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∃ k, MopB c (single 0 1 + single n s) k = s • y) :
    ∀ j, y j ≠ 0 → (j:ℂ) + c = n := by
  set U := LinearMap.range (MopB c (single 0 1 + single n 1))
  -- every `φ_γ(y)` lies in `U`
  have hU : ∀ γ : ℂ, γ ≠ 0 → phiL γ y ∈ U := by
    intro γ hγ
    obtain ⟨k, hk⟩ := h (γ ^ (-n)) (zpow_ne_zero _ hγ)
    have e : phiL γ (single 0 1 + single n (γ ^ (-n))) = single 0 1 + single n 1 := by
      rw [map_add, phiL_single, phiL_single, ← zpow_add₀ hγ]; simp
    have := congrArg (phiL γ) hk
    rw [← MopB_phi c γ hγ, e, map_smul] at this
    refine ⟨(γ ^ n) • phiL γ k, ?_⟩
    rw [map_smul, this, smul_smul, ← zpow_add₀ hγ]; simp
  intro j hj
  -- `t^j ∈ U`
  have hmem : single j (1:ℂ) ∈ U := by
    by_contra hnot
    obtain ⟨f, hf, hfU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hf0 : ∀ u ∈ U, f u = 0 := by
      intro u hu
      have : f u ∈ U.map f := ⟨u, hu, rfl⟩
      rw [hfU] at this; simpa using this
    set z : ℤ →₀ ℂ := Finsupp.onFinset y.support (fun l => y l * f (single l 1))
      (by intro l hl; by_contra h'; simp at h'; simp [h'] at hl)
    have hz : z = 0 := by
      apply laurent_vanish
      intro γ hγ
      have h1 := hf0 _ (hU γ hγ)
      rw [phi_sum, map_finsuppSum] at h1
      simp only [map_smul, smul_eq_mul] at h1
      rw [Finsupp.onFinset_sum]
      · rw [Finsupp.sum] at h1; rw [← h1]; apply Finset.sum_congr rfl; intro l _; ring
      · intro l; simp
    have := congrArg (fun w : ℤ →₀ ℂ => w j) hz
    simp [z] at this
    rcases this with h' | h'
    · exact hj h'
    · exact hf h'
  obtain ⟨k, hk⟩ := hmem
  apply lem_monomial c n j hn 1 one_ne_zero k
  intro r
  have := congrArg (fun w : ℤ →₀ ℂ => w (j + r * n)) hk
  simp only [MopB_apply] at this
  have e : witt (single 0 1 + single n 1) = L 0 + L n := by simp [L]
  rw [e] at this; rw [this]
  simp only [single_apply]
  by_cases hr : r = 0
  · subst hr; simp
  · rw [if_neg, if_neg hr]
    intro h'; apply hr
    have : r * n = 0 := by omega
    exact (mul_eq_zero.1 this).resolve_right hn

/-- Lemma lem:chain: if for every `s ∈ ℂ*` there is `k` with `M_c(t^i + st^n)k = sy`, then
`y_j = 0` whenever `j + c ≠ n + i`. -/
theorem chain (c : ℂ) (i n : ℤ) (hin : i ≠ n) (y : ℤ →₀ ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∃ k, MopB c (single i 1 + single n s) k = s • y) :
    ∀ j, y j ≠ 0 → (j:ℂ) + c = n + i := by
  have h' : ∀ s : ℂ, s ≠ 0 → ∃ k, MopB (c - i) (single 0 1 + single (n - i) s) k = s • shiftL (-i) y := by
    intro s hs
    obtain ⟨k, hk⟩ := h s hs
    refine ⟨k, ?_⟩
    have e : single i (1:ℂ) + single n s = shiftL i (single 0 1 + single (n - i) s) := by
      simp [shiftL, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [e, MopB_shift] at hk
    have := congrArg (shiftL (-i)) hk
    have inv : ∀ R, shiftL (-i) (shiftL i R) = R := by
      intro R; ext N; simp [shiftL_apply]
    rw [inv] at this; rw [this]
    ext N; simp [shiftL_apply]
  intro j hj
  have := chain0 (c - i) (n - i) (by omega) (shiftL (-i) y) h' (j - i) (by rw [shiftL_apply]; simpa using hj)
  push_cast at this; linear_combination this


/-! ### Lemma lem:localinner -/

lemma MopB_single_left (c : ℂ) (j : ℤ) (k : ℤ →₀ ℂ) (N : ℤ) :
    MopB c (single j 1) k N = ((((N - j : ℤ) : ℂ) + c + (-1) * j) * k (N - j)) := by
  rw [MopB_coef, Finsupp.sum_single_index] <;> simp

/-- Lemma lem:localinner (`b = -1` form `M_c`): if `T(P) ∈ im M_c(P)` for every `P`, then
`T = M_c(·)k₀` for some `k₀`. -/
theorem localinner (c : ℂ) (T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (h : ∀ P, ∃ k, MopB c P k = T P) :
    ∃ k0, ∀ P, T P = MopB c P k0 := by
  -- step 1
  obtain ⟨k1, hk1⟩ := h (single 0 1)
  set T1 := T - (MopB c).flip k1
  have h1 : ∀ P, ∃ k, MopB c P k = T1 P := by
    intro P; obtain ⟨k, hk⟩ := h P
    exact ⟨k - k1, by simp [T1, hk]⟩
  have T1_0 : T1 (single 0 1) = 0 := by simp [T1, hk1]
  -- step 2
  set y := T1 (single 1 1)
  have hy : ∀ j, y j ≠ 0 → (j:ℂ) + c = 1 := by
    have := chain c 0 1 (by norm_num) y (by
      intro s hs
      obtain ⟨k, hk⟩ := h1 (single 0 1 + single 1 s)
      refine ⟨k, ?_⟩
      rw [hk, map_add, T1_0, zero_add, show single (1:ℤ) s = s • single 1 1 by simp, map_smul])
    intro j hj; simpa using this j hj
  set k2 : ℤ →₀ ℂ := -(shiftL (-1) y)
  have hk2a : MopB c (single 0 1) k2 = 0 := by
    ext N; rw [MopB_single_left]; simp only [k2, Finsupp.neg_apply, shiftL_apply]
    by_cases h0 : y (N - 0 - -1) = 0
    · have : y (N + 1) = 0 := by simpa using h0
      simp [this]
    · have := hy _ h0; push_cast at this ⊢
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      rw [show (N:ℂ) - 0 + c + -1 * 0 = 0 by linear_combination this]; simp
  have hk2b : MopB c (single 1 1) k2 = y := by
    ext N; rw [MopB_single_left]; simp only [k2, Finsupp.neg_apply, shiftL_apply]
    rw [show N - 1 - -1 = N by ring]
    by_cases h0 : y N = 0
    · simp [h0]
    · have := hy N h0; push_cast
      have e : (N:ℂ) - 1 + c + -1 * 1 = -1 := by linear_combination this
      rw [e]; ring
  set T2 := T1 - (MopB c).flip k2
  have h2 : ∀ P, ∃ k, MopB c P k = T2 P := by
    intro P; obtain ⟨k, hk⟩ := h1 P
    exact ⟨k - k2, by simp [T2, hk]⟩
  have T2_0 : T2 (single 0 1) = 0 := by simp [T2, T1_0, hk2a]
  have T2_1 : T2 (single 1 1) = 0 := by simp [T2, y, hk2b]
  -- step 3
  have T2_n : ∀ n, T2 (single n 1) = 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; exact T2_0
    by_cases hn1 : n = 1
    · subst hn1; exact T2_1
    set y' := T2 (single n 1)
    have hyp : ∀ i : ℤ, T2 (single i 1) = 0 → i ≠ n → ∀ j, y' j ≠ 0 → (j:ℂ) + c = n + i := by
      intro i hi hin
      apply chain c i n hin y'
      intro s hs
      obtain ⟨k, hk⟩ := h2 (single i 1 + single n s)
      refine ⟨k, ?_⟩
      rw [hk, map_add, hi, zero_add, show single n s = s • single n 1 by simp, map_smul]
    ext j
    by_contra hj
    have e0 := hyp 0 T2_0 (Ne.symm hn0) j hj
    have e1 := hyp 1 T2_1 (Ne.symm hn1) j hj
    push_cast at e0 e1
    have : (0:ℂ) = 1 := by linear_combination e1 - e0
    exact zero_ne_one this
  have T2_zero : ∀ P, T2 P = 0 := by
    intro P
    induction P using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg, add_zero]
    | single n x => rw [show single n x = x • single n 1 by simp, map_smul, T2_n, smul_zero]
  refine ⟨k1 + k2, fun P => ?_⟩
  have := T2_zero P
  simp only [T2, T1, LinearMap.sub_apply, LinearMap.flip_apply] at this
  rw [map_add]; linear_combination (norm := module) this

/-! ### Lemma lem:separation and Corollary cor:scalar, `b = -1` -/

lemma norm_int_mul_ge (m r : ℤ) (hr : 0 < r) (hm : m ≠ 0) : (r:ℝ) ≤ ‖((m * r : ℤ) : ℂ)‖ := by
  rw [Complex.norm_intCast]
  have : r ≤ |m * r| := by
    rw [abs_mul, abs_of_pos hr]
    have : 1 ≤ |m| := Int.one_le_abs hm
    nlinarith
  exact_mod_cast this

/-- Lemma lem:separation for `b = -1`: for every finite `S ⊂ ℤ` there are `n` and `r ≥ 1` with
`im M_a(t^n + t^{n+r}) ∩ ℂ[t^{±1}]_S = 0`. (A large integer `r` suffices; no prime is needed.) -/
theorem separation (a : ℂ) (S : Finset ℤ) :
    ∃ n r : ℤ, 0 < r ∧ ∀ Y k : ℤ →₀ ℂ, Y.support ⊆ S →
      MopB a (single n 1 + single (n + r) 1) k = Y → Y = 0 := by
  set Bs : ℝ := ∑ N ∈ S, ‖(N:ℂ) + a‖
  set Ds : ℤ := ∑ N ∈ S, |N|
  set n : ℤ := (⌈Bs⌉₊ : ℤ) + 1
  set r : ℤ := 3 * n + 2 * Ds + 1
  have hBs : ∀ N ∈ S, ‖(N:ℂ) + a‖ ≤ Bs := fun N hN =>
    Finset.single_le_sum (f := fun N : ℤ => ‖(N:ℂ) + a‖) (fun _ _ => norm_nonneg _) hN
  have hDs : ∀ N ∈ S, |N| ≤ Ds := fun N hN =>
    Finset.single_le_sum (f := fun N : ℤ => |N|) (fun _ _ => abs_nonneg _) hN
  have hDs0 : 0 ≤ Ds := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hn0 : (Bs:ℝ) < n := by
    have := Nat.le_ceil Bs; simp only [n]; push_cast; linarith
  have hnpos : 0 < n := by simp only [n]; omega
  have hr : 0 < r := by simp only [r]; omega
  refine ⟨n, r, hr, fun Y k hY hk => ?_⟩
  ext N
  by_cases hN : N ∈ S
  swap
  · simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra h; exact hN (hY (by simpa using h))
  set A : ℂ := (N:ℂ) + a - 2 * n
  -- `A + m r ≠ 0` for all integers m
  have hA : ∀ m : ℤ, A + m * r ≠ 0 := by
    intro m hm
    have hAn : ‖A‖ < r := by
      calc ‖A‖ ≤ ‖(N:ℂ) + a‖ + ‖(2 * n : ℂ)‖ := norm_sub_le _ _
        _ = ‖(N:ℂ) + a‖ + 2 * n := by
            rw [show (2 * n : ℂ) = ((2 * n : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast]
            push_cast; rw [abs_of_pos (by positivity)]
        _ < r := by
            have := hBs N hN; simp only [r]; push_cast
            have : (0:ℝ) ≤ Ds := by exact_mod_cast hDs0
            linarith
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Int.cast_zero, zero_mul, add_zero, A] at hm
      have : ‖(N:ℂ) + a‖ = 2 * n := by
        rw [show (N:ℂ) + a = ((2 * n : ℤ) : ℂ) by push_cast; linear_combination hm,
          Complex.norm_intCast]
        push_cast; rw [abs_of_pos (by positivity)]
      have := hBs N hN; have : (0:ℝ) < n := by exact_mod_cast hnpos
      linarith
    · have hAeq : A = -((m * r : ℤ) : ℂ) := by push_cast; linear_combination hm
      have := norm_int_mul_ge m r hr hm0
      rw [hAeq, norm_neg] at hAn; linarith
  -- restrict `k` to the residue class of `N - n` modulo `r`
  set j := N - n
  set k' : ℤ →₀ ℂ := k.filter (fun i => r ∣ i - j)
  have hk' : br a (-1) (eta k') (L n + L (n + r)) = Y N • I (n + j) + (0:ℂ) • I (n + r + j) := by
    ext ⟨t, M⟩
    rcases t with _ | _
    · simp [br_eta_L_false, I]
    · simp only [map_add, Finsupp.add_apply, br_eta_L_true, I, Finsupp.smul_apply, single_apply,
        smul_eq_mul, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero, zero_mul, ite_self,
        add_zero]
      have hMY := congrArg (fun w : ℤ →₀ ℂ => w M) hk
      simp only [MopB_apply] at hMY
      have ew : witt (single n 1 + single (n + r) 1) = L n + L (n + r) := by simp [L]
      rw [ew] at hMY
      simp only [map_add, Finsupp.add_apply, br_eta_L_true] at hMY
      by_cases hdiv : r ∣ M - N
      · have f1 : k' (M - n) = k (M - n) := by
          simp only [k', Finsupp.filter_apply]; rw [if_pos]; simp only [j]
          rw [show M - n - (N - n) = M - N by ring]; exact hdiv
        have f2 : k' (M - (n + r)) = k (M - (n + r)) := by
          simp only [k', Finsupp.filter_apply]; rw [if_pos]; simp only [j]
          rw [show M - (n + r) - (N - n) = M - N - r by ring]; exact dvd_sub hdiv dvd_rfl
        rw [f1, f2, hMY]
        by_cases hMN : M = N
        · subst hMN; simp [j]
        · rw [if_neg (by simp only [j]; omega)]
          by_contra hYM
          have hMS : M ∈ S := hY (by simpa using hYM)
          obtain ⟨q, hq⟩ := hdiv
          have hq0 : q ≠ 0 := by intro h0; apply hMN; rw [h0, mul_zero] at hq; omega
          have h1 := hDs M hMS; have h2 := hDs N hN
          have : r ≤ |M - N| := by rw [hq, abs_mul, abs_of_pos hr]; have := Int.one_le_abs hq0; nlinarith
          have : |M - N| ≤ |M| + |N| := abs_sub _ _
          simp only [r] at *; omega
      · have f1 : k' (M - n) = 0 := by
          simp only [k', Finsupp.filter_apply]; rw [if_neg]; simp only [j]
          rw [show M - n - (N - n) = M - N by ring]; exact hdiv
        have f2 : k' (M - (n + r)) = 0 := by
          simp only [k', Finsupp.filter_apply]; rw [if_neg]; simp only [j]
          rw [show M - (n + r) - (N - n) = M - N - r by ring]
          intro h'; exact hdiv (by have := dvd_add h' (dvd_refl r); simpa using this)
        rw [f1, f2]; simp only [mul_zero, add_zero]
        rw [if_neg]; simp only [j]; intro h'; apply hdiv; rw [show M - N = 0 by omega]; exact dvd_zero r
  have tp := (lem_twopoint a (-1) j n (n + r) (by omega) (Y N) 0 k' hk').2
  simp only at tp
  have := tp (by
      intro l _ _; have := hA l; simp only [j, A] at this ⊢; push_cast
      intro h'; apply this; linear_combination h')
    (by
      intro l _; have := hA (l - 1); simp only [j, A] at this ⊢; push_cast
      intro h'; apply this; push_cast; linear_combination h')
  simp only [zero_mul] at this
  have hc' : (j:ℂ) + a + (-1) * ((n + r : ℤ) : ℂ) + (0:ℤ) * ((n + r - n : ℤ) : ℂ) ≠ 0 := by
    have := hA (-1); simp only [j, A] at this ⊢; push_cast; intro h'; apply this; push_cast
    linear_combination h'
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 this).resolve_right hc'

/-- Corollary cor:scalar, `b = -1`: if for every `Q` and every `P = t^n + t^{n+r}` (`r ≥ 1`)
there is `ν` with `H(Q) - νQ ∈ im M_a(P)`, then `H` is a scalar map. -/
theorem scalar (a : ℂ) (H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
    (h : ∀ Q : ℤ →₀ ℂ, ∀ n r : ℤ, 0 < r → ∃ ν : ℂ, ∃ k, MopB a (single n 1 + single (n + r) 1) k = H Q - ν • Q) :
    ∃ ν0 : ℂ, ∀ Q, H Q = ν0 • Q := by
  have loc : ∀ Q, ∃ ν : ℂ, H Q = ν • Q := by
    intro Q
    obtain ⟨n, r, hr, hsep⟩ := separation a ((H Q).support ∪ Q.support)
    obtain ⟨ν, k, hk⟩ := h Q n r hr
    refine ⟨ν, ?_⟩
    have := hsep (H Q - ν • Q) k (by
      intro N hN; simp only [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply] at hN
      simp only [Finset.mem_union, Finsupp.mem_support_iff]
      by_contra hc; push_neg at hc; apply hN; rw [hc.1, hc.2]; simp) hk
    exact sub_eq_zero.1 this
  obtain ⟨ν0, h0⟩ := loc (single 0 1)
  refine ⟨ν0, ?_⟩
  have hj : ∀ j, H (single j 1) = ν0 • single j 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; exact h0
    obtain ⟨νj, hνj⟩ := loc (single j 1)
    obtain ⟨μ, hμ⟩ := loc (single 0 1 + single j 1)
    rw [map_add, h0, hνj] at hμ
    have e0 := congrArg (fun w : ℤ →₀ ℂ => w 0) hμ
    have ej := congrArg (fun w : ℤ →₀ ℂ => w j) hμ
    simp [single_apply, hj0, Ne.symm hj0] at e0 ej
    rw [hνj, ej, ← e0]
  intro Q
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, smul_add]
  | single j x => rw [show single j x = x • single j 1 by simp, map_smul, hj, smul_comm]


/-! ### Parts of elements and brackets -/

noncomputable def wpL : W →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lcomapDomain (fun j => (false, j)) (by intro u v h; simpa using h)

lemma wpL_apply (x : W) (N : ℤ) : wpL x N = x (false, N) := by
  simp [wpL, Finsupp.lcomapDomain, Finsupp.comapDomain_apply]
lemma ipL_apply (x : W) (N : ℤ) : ipL x N = x (true, N) := by
  simp [ipL, Finsupp.lcomapDomain, Finsupp.comapDomain_apply]

@[simp] lemma wpL_witt (P : ℤ →₀ ℂ) : wpL (witt P) = P := by ext N; rw [wpL_apply, witt_apply_false]
@[simp] lemma wpL_eta (Q : ℤ →₀ ℂ) : wpL (eta Q) = 0 := by ext N; rw [wpL_apply, eta_apply_false]; rfl
@[simp] lemma ipL_witt (P : ℤ →₀ ℂ) : ipL (witt P) = 0 := by ext N; rw [ipL_apply, witt_apply_true]; rfl
@[simp] lemma ipL_eta (Q : ℤ →₀ ℂ) : ipL (eta Q) = Q := by ext N; rw [ipL_apply, eta_apply_true]

lemma decompL (x : W) : x = witt (wpL x) + eta (ipL x) := by
  ext ⟨t, n⟩; rcases t with _ | _ <;>
    simp [witt_apply_false, witt_apply_true, eta_apply_true, eta_apply_false, wpL_apply, ipL_apply]

lemma DI_apply (x : W) (t : Bool) (N : ℤ) : (DI x) (t, N) = if t then x (t, N) else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single i c => obtain ⟨_|_, n⟩ := i <;> rcases t with _ | _ <;> simp [single_apply]

@[simp] lemma wpL_DI (x : W) : wpL (DI x) = 0 := by ext N; rw [wpL_apply, DI_apply]; simp
@[simp] lemma ipL_DI (x : W) : ipL (DI x) = ipL x := by ext N; rw [ipL_apply, ipL_apply, DI_apply]; simp

lemma DI_eq_eta (x : W) : DI x = eta (ipL x) := by
  ext ⟨t, N⟩; rcases t with _ | _ <;> simp [DI_apply, eta_apply_true, eta_apply_false, ipL_apply]

lemma wpL_of_I (X : W) (h : DI X = X) : wpL X = 0 := by rw [← h, wpL_DI]
lemma ipL_of_W (X : W) (h : DI X = 0) : ipL X = 0 := by rw [← ipL_DI, h, map_zero]

@[simp] lemma wpL_br_wI (c : ℂ) (p Q : ℤ →₀ ℂ) : wpL (br c (-1) (witt p) (eta Q)) = 0 :=
  wpL_of_I _ (DI_br_wI c (-1) p Q)
@[simp] lemma wpL_br_Iw (c : ℂ) (k P : ℤ →₀ ℂ) : wpL (br c (-1) (eta k) (witt P)) = 0 :=
  wpL_of_I _ (DI_br_Iw c (-1) k P)
@[simp] lemma ipL_br_ww (c : ℂ) (p P : ℤ →₀ ℂ) : ipL (br c (-1) (witt p) (witt P)) = 0 :=
  ipL_of_W _ (DI_br_ww c (-1) p P)
@[simp] lemma ipL_br_Iw (c : ℂ) (k P : ℤ →₀ ℂ) : ipL (br c (-1) (eta k) (witt P)) = MopB c P k := by
  rw [br_eq_eta, ipL_eta]
@[simp] lemma ipL_br_wI (c : ℂ) (p Q : ℤ →₀ ℂ) : ipL (br c (-1) (witt p) (eta Q)) = -MopB c p Q := by
  rw [br_antisymm, map_neg, ipL_br_Iw]

lemma wpL_relab (X : W) : wpL X = ipL (relab X) := by
  ext N; rw [wpL_apply, ipL_apply]
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i c => obtain ⟨_|_, n⟩ := i <;> simp [relab, single_apply]

@[simp] lemma wpL_br_ww (c : ℂ) (p P : ℤ →₀ ℂ) : wpL (br c (-1) (witt p) (witt P)) = MopB 0 P p := by
  rw [wpL_relab, relab_witt_br, br_eq_eta, ipL_eta]

lemma isDer_add (a : ℂ) (d e : W →ₗ[ℂ] W) (hd : IsDer a (-1) d) (he : IsDer a (-1) e) :
    IsDer a (-1) (d + e) := by
  intro x y; simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, hd x y, he x y]; abel
lemma isDer_smul (a ν : ℂ) (d : W →ₗ[ℂ] W) (hd : IsDer a (-1) d) : IsDer a (-1) (ν • d) := by
  intro x y; simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hd x y, smul_add]

/-! ### Theorem thm:LieLocDer, `b = -1` -/

/-- `E` is a local derivation, with the derivations written as `ad(p+kη) + νD_I`. -/
def LocD (a : ℂ) (E : W →ₗ[ℂ] W) : Prop :=
  ∀ x, ∃ (p k : ℤ →₀ ℂ) (ν : ℂ), E x = br a (-1) (witt p + eta k) x + ν • DI x

lemma locD_sub (a : ℂ) (E : W →ₗ[ℂ] W) (hE : LocD a E) (p0 k0 : ℤ →₀ ℂ) :
    LocD a (E - br a (-1) (witt p0 + eta k0)) := by
  intro x
  obtain ⟨p, k, ν, h⟩ := hE x
  refine ⟨p - p0, k - k0, ν, ?_⟩
  simp only [LinearMap.sub_apply, h, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; abel

/-- Theorem thm:LieLocDer, `b = -1`: every local derivation of `W(a,-1)` is a derivation
(given Theorem thm:LieDer, `Der W(a,-1) = {ad z + νD_I}`, as hypothesis `HDer`). -/
theorem lieLocDer (a : ℂ) (HDer : ∀ d, IsDer a (-1) d → ∃ (z : W) (ν : ℂ), d = br a (-1) z + ν • DI)
    (Δ : W →ₗ[ℂ] W) (hΔ : ∀ x, ∃ d : W →ₗ[ℂ] W, IsDer a (-1) d ∧ Δ x = d x) : IsDer a (-1) Δ := by
  have L0 : LocD a Δ := by
    intro x
    obtain ⟨d, hd, hx⟩ := hΔ x
    obtain ⟨z, ν, rfl⟩ := HDer d hd
    refine ⟨wpL z, ipL z, ν, ?_⟩
    rw [hx, ← decompL z]; rfl
  -- step 1: the Witt part
  set T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := wpL ∘ₗ Δ ∘ₗ witt
  obtain ⟨p0, hp0⟩ := localinner 0 T (by
    intro P
    obtain ⟨p, k, ν, h⟩ := L0 (witt P)
    refine ⟨p, ?_⟩
    simp only [T, LinearMap.comp_apply, h, map_add, LinearMap.add_apply, map_smul, wpL_br_ww,
      wpL_br_Iw, wpL_DI, smul_zero, add_zero])
  set Δ1 := Δ - br a (-1) (witt p0 + eta 0)
  have L1 : LocD a Δ1 := locD_sub a Δ L0 p0 0
  have hW1 : ∀ P, wpL (Δ1 (witt P)) = 0 := by
    intro P
    have := hp0 P
    simp only [T, LinearMap.comp_apply] at this
    simp only [Δ1, LinearMap.sub_apply, map_sub, map_zero, add_zero, wpL_br_ww, this, sub_self]
  -- step 2: the `I`-part on the Witt elements
  set U : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := ipL ∘ₗ Δ1 ∘ₗ witt
  obtain ⟨k0, hk0⟩ := localinner a U (by
    intro P
    obtain ⟨p, k, ν, h⟩ := L1 (witt P)
    refine ⟨k, ?_⟩
    simp only [U, LinearMap.comp_apply, h, map_add, LinearMap.add_apply, map_smul, ipL_br_ww,
      ipL_br_Iw, ipL_DI, ipL_witt, smul_zero, add_zero, zero_add])
  set Δ2 := Δ1 - br a (-1) (witt 0 + eta k0)
  have L2 : LocD a Δ2 := locD_sub a Δ1 L1 0 k0
  have hP2 : ∀ P, Δ2 (witt P) = 0 := by
    intro P
    have hu := hk0 P
    simp only [U, LinearMap.comp_apply] at hu
    have e1 : wpL (Δ2 (witt P)) = 0 := by
      simp only [Δ2, LinearMap.sub_apply, map_sub, map_zero, zero_add, wpL_br_Iw, hW1, sub_zero]
    have e2 : ipL (Δ2 (witt P)) = 0 := by
      simp only [Δ2, LinearMap.sub_apply, map_sub, map_zero, zero_add, ipL_br_Iw, hu, sub_self]
    rw [decompL (Δ2 (witt P)), e1, e2, map_zero, map_zero, add_zero]
  have hQ2 : ∀ Q, Δ2 (eta Q) = eta (ipL (Δ2 (eta Q))) := by
    intro Q
    obtain ⟨p, k, ν, h⟩ := L2 (eta Q)
    have : wpL (Δ2 (eta Q)) = 0 := by
      rw [h]; simp only [map_add, LinearMap.add_apply, map_smul, wpL_br_wI, br_II, map_zero,
        wpL_DI, smul_zero, add_zero]
    calc Δ2 (eta Q) = witt (wpL (Δ2 (eta Q))) + eta (ipL (Δ2 (eta Q))) := decompL _
      _ = eta (ipL (Δ2 (eta Q))) := by rw [this, map_zero, zero_add]
  -- step 3: the `I`-part on `I` is scalar
  set H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := ipL ∘ₗ Δ2 ∘ₗ eta
  obtain ⟨ν0, hν0⟩ := scalar a H (by
    intro Q n r hr
    set P : ℤ →₀ ℂ := single n 1 + single (n + r) 1
    have hP : P ≠ 0 := by
      intro h0; have := congrArg (fun w : ℤ →₀ ℂ => w n) h0
      simp [P, single_apply, show ¬ (n + r = n) by omega] at this
    obtain ⟨p, k, ν, h⟩ := L2 (witt P + eta Q)
    rw [map_add, hP2, zero_add] at h
    have hw := congrArg wpL h
    simp only [map_add, LinearMap.add_apply, map_smul, wpL_br_ww, wpL_br_wI, wpL_br_Iw, br_II,
      map_zero, wpL_DI, smul_zero, add_zero] at hw
    rw [hQ2, wpL_eta] at hw
    have hbr : br a (-1) (witt p) (witt P) = 0 := by
      rw [decompL (br a (-1) (witt p) (witt P)), wpL_br_ww, ← hw, ipL_br_ww, map_zero, map_zero,
        add_zero]
    obtain ⟨l, rfl⟩ := kernels_A a (-1) p P hP hbr
    have hi := congrArg ipL h
    simp only [map_add, LinearMap.add_apply, map_smul, ipL_br_ww, ipL_br_wI, ipL_br_Iw, br_II,
      map_zero, ipL_DI, ipL_witt, ipL_eta, smul_zero, zero_add, add_zero, LinearMap.smul_apply] at hi
    rw [hQ2, ipL_eta] at hi
    refine ⟨ν, k - l • Q, ?_⟩
    simp only [H, LinearMap.comp_apply, map_sub, map_smul]
    rw [hi]; module)
  -- conclusion
  have hΔeq : Δ = br a (-1) (witt p0 + eta k0) + ν0 • DI := by
    refine LinearMap.ext (fun x => ?_)
    have h2 : Δ2 x = ν0 • DI x := by
      have hx := decompL x
      have h3 := hν0 (ipL x); simp only [H, LinearMap.comp_apply] at h3
      calc Δ2 x = Δ2 (witt (wpL x)) + Δ2 (eta (ipL x)) := by rw [← map_add, ← hx]
        _ = eta (ν0 • ipL x) := by rw [hP2, zero_add, hQ2, h3]
        _ = ν0 • DI x := by rw [map_smul, DI_eq_eta]
    have : Δ x = Δ2 x + br a (-1) (witt 0 + eta k0) x + br a (-1) (witt p0 + eta 0) x := by
      simp [Δ2, Δ1]
    rw [this, h2]; simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zero,
      zero_add, add_zero]
    abel
  rw [hΔeq]
  exact isDer_add a _ _ (der_ad a (-1) _) (isDer_smul a ν0 DI (der_DI a (-1)))

end Wab
