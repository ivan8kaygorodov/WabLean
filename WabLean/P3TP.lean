/-
  PART 3, §6: local and 2-local derivations of the transposed Poisson algebras W_u(a,-1).
  * Laurent multiplication `lmul`, top/bottom coefficients of a product;
  * Lemma lem:test-m (C);
  * Theorem thm:TPLocDer for W_u(a,-1); Theorem thm:2locder for W_u(a,-1).
-/
import WabLean.P3Local

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-! ### Laurent multiplication -/

/-- the product of Laurent polynomials (via the standard product of Witt parts). -/
noncomputable def lmul (R X : ℤ →₀ ℂ) : ℤ →₀ ℂ := wpL (st (witt R) (witt X))

lemma lmul_coef (R X : ℤ →₀ ℂ) (N : ℤ) : lmul R X N = R.sum (fun j c => c * X (N - j)) := by
  rw [lmul, wpL_apply]
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg, Finsupp.sum_add_index']
    · intro j; simp
    · intro j c1 c2; ring
  | single j c =>
    rw [Finsupp.sum_single_index (by simp)]
    induction X using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
    | single l d =>
      simp [stB, single_apply]
      split_ifs <;> first | ring1 | (exfalso; omega) | simp_all

lemma st_ww (R X : ℤ →₀ ℂ) : st (witt R) (witt X) = witt (lmul R X) := by
  rw [decompL (st (witt R) (witt X)), lmul]
  have : ipL (st (witt R) (witt X)) = 0 := by
    apply ipL_of_W
    wind R i c => wind X j d => simp [stB]
  rw [this, map_zero, add_zero]

lemma st_wI_coef (R X : ℤ →₀ ℂ) (N : ℤ) :
    (st (witt R) (eta X)) (true, N) = (st (witt R) (witt X)) (false, N) := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single j c =>
    induction X using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]
    | single l d => simp [stB, single_apply]

lemma st_wI (R X : ℤ →₀ ℂ) : st (witt R) (eta X) = eta (lmul R X) := by
  have h1 : DI (st (witt R) (eta X)) = st (witt R) (eta X) := by
    wind R i c => wind X j d => simp [stB]
  rw [decompL (st (witt R) (eta X)), wpL_of_I _ h1, map_zero, zero_add]
  congr 1; ext N
  rw [ipL_apply, st_wI_coef, lmul, wpL_apply]

lemma lmul_comm (R X : ℤ →₀ ℂ) : lmul R X = lmul X R := by simp only [lmul, st_comm]

lemma st_Iw (w A : ℤ →₀ ℂ) : st (eta w) (witt A) = eta (lmul A w) := by rw [st_comm, st_wI]

/-- `D_c` on Laurent polynomials is `M_c(1)`. -/
lemma Dfull_witt (a : ℂ) (Y : ℤ →₀ ℂ) : Dfull a (witt Y) = witt (MopB 0 (single 0 1) Y) := by
  ext ⟨t, N⟩; rcases t with _ | _
  · rw [witt_apply_false, MopB_single_left]
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
    | single l d => simp [DfullB, single_apply]; split_ifs <;> simp_all <;> ring
  · rw [witt_apply_true]
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
    | single l d => simp [DfullB, single_apply]

lemma Dfull_eta (a : ℂ) (Y : ℤ →₀ ℂ) : Dfull a (eta Y) = eta (MopB a (single 0 1) Y) := by
  ext ⟨t, N⟩; rcases t with _ | _
  · rw [eta_apply_false]
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
    | single l d => simp [DfullB, single_apply]
  · rw [eta_apply_true, MopB_single_left]
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
    | single l d => simp [DfullB, single_apply]; split_ifs <;> simp_all <;> ring

/-! ### Top and bottom coefficients of a product -/

lemma lmul_top (R X : ℤ →₀ ℂ) (hR : R ≠ 0) (hX : X ≠ 0) :
    lmul R X (R.support.max' (support_nonempty_iff.2 hR) + X.support.max' (support_nonempty_iff.2 hX)) =
      R (R.support.max' (support_nonempty_iff.2 hR)) * X (X.support.max' (support_nonempty_iff.2 hX)) := by
  rw [lmul_coef, Finsupp.sum, Finset.sum_eq_single (R.support.max' (support_nonempty_iff.2 hR))]
  · simp
  · intro j hj hjn
    have h1 := R.support.le_max' j hj
    have h2 : X (R.support.max' (support_nonempty_iff.2 hR) + X.support.max' (support_nonempty_iff.2 hX) - j) = 0 := by
      by_contra hc; have := X.support.le_max' _ (by simpa using hc); omega
    simp [h2]
  · intro h; exact absurd (R.support.max'_mem _) h

lemma lmul_bot (R X : ℤ →₀ ℂ) (hR : R ≠ 0) (hX : X ≠ 0) :
    lmul R X (R.support.min' (support_nonempty_iff.2 hR) + X.support.min' (support_nonempty_iff.2 hX)) =
      R (R.support.min' (support_nonempty_iff.2 hR)) * X (X.support.min' (support_nonempty_iff.2 hX)) := by
  rw [lmul_coef, Finsupp.sum, Finset.sum_eq_single (R.support.min' (support_nonempty_iff.2 hR))]
  · simp
  · intro j hj hjn
    have h1 := R.support.min'_le j hj
    have h2 : X (R.support.min' (support_nonempty_iff.2 hR) + X.support.min' (support_nonempty_iff.2 hX) - j) = 0 := by
      by_contra hc; have := X.support.min'_le _ (by simpa using hc); omega
    simp [h2]
  · intro h; exact absurd (R.support.min'_mem _) h

/-! ### Lemma lem:test-m (C) -/

/-- Lemma lem:test-m (C): if `X ≠ 0` and `D_c((α+βt)(1+t)X) = 0` then `α = β = 0`;
here `(α+βt)(1+t) = αP_0 + βP_1`. -/
theorem test_m_C (c α β : ℂ) (X : ℤ →₀ ℂ) (hX : X ≠ 0)
    (h : MopB c (single 0 1) (lmul (α • Pt 0 + β • Pt 1) X) = 0) : α = 0 ∧ β = 0 := by
  set R := α • Pt 0 + β • Pt 1
  by_contra hab
  have hR0 : R 0 = α := by simp [R, Pt, single_apply]
  have hR1 : R 1 = α + β := by simp [R, Pt, single_apply]
  have hR2 : R 2 = β := by simp [R, Pt, single_apply]
  have hR : R ≠ 0 := by
    intro h0
    apply hab
    have e0 := congrArg (fun w : ℤ →₀ ℂ => w 0) h0
    have e2 := congrArg (fun w : ℤ →₀ ℂ => w 2) h0
    simp only [hR0, hR2, Finsupp.coe_zero, Pi.zero_apply] at e0 e2
    exact ⟨e0, e2⟩
  -- the support of `R` has two different points
  have hwid : R.support.min' (support_nonempty_iff.2 hR) < R.support.max' (support_nonempty_iff.2 hR) := by
    rcases eq_or_ne α 0 with ha | ha
    · have hb : β ≠ 0 := by intro hb; exact hab ⟨ha, hb⟩
      have m1 : 1 ∈ R.support := by simp [hR1, ha, hb]
      have m2 : 2 ∈ R.support := by simp [hR2, hb]
      exact lt_of_le_of_lt (R.support.min'_le 1 m1) (lt_of_lt_of_le (by norm_num) (R.support.le_max' 2 m2))
    · have m0 : 0 ∈ R.support := by simp [hR0, ha]
      by_cases hb : β = 0
      · have m1 : 1 ∈ R.support := by simp [hR1, hb, ha]
        exact lt_of_le_of_lt (R.support.min'_le 0 m0) (lt_of_lt_of_le (by norm_num) (R.support.le_max' 1 m1))
      · have m2 : 2 ∈ R.support := by simp [hR2, hb]
        exact lt_of_le_of_lt (R.support.min'_le 0 m0) (lt_of_lt_of_le (by norm_num) (R.support.le_max' 2 m2))
  -- kernel of `D_c`: `(N + c) Y_N = 0`
  have hker : ∀ N : ℤ, ((N:ℂ) + c) * lmul R X N = 0 := by
    intro N
    have := congrArg (fun w : ℤ →₀ ℂ => w N) h
    simp only [MopB_single_left, Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this
  have top := lmul_top R X hR hX
  have bot := lmul_bot R X hR hX
  have ht : lmul R X (R.support.max' (support_nonempty_iff.2 hR) + X.support.max' (support_nonempty_iff.2 hX)) ≠ 0 := by
    rw [top]; exact mul_ne_zero (by simpa using R.support.max'_mem _) (by simpa using X.support.max'_mem _)
  have hb : lmul R X (R.support.min' (support_nonempty_iff.2 hR) + X.support.min' (support_nonempty_iff.2 hX)) ≠ 0 := by
    rw [bot]; exact mul_ne_zero (by simpa using R.support.min'_mem _) (by simpa using X.support.min'_mem _)
  have e1 := (mul_eq_zero.1 (hker _)).resolve_right ht
  have e2 := (mul_eq_zero.1 (hker _)).resolve_right hb
  have hXle := X.support.min'_le _ (X.support.max'_mem (support_nonempty_iff.2 hX))
  have : ((R.support.max' (support_nonempty_iff.2 hR) + X.support.max' (support_nonempty_iff.2 hX) : ℤ) : ℂ) =
      ((R.support.min' (support_nonempty_iff.2 hR) + X.support.min' (support_nonempty_iff.2 hX) : ℤ) : ℂ) := by
    linear_combination e1 - e2
  have := Int.cast_injective this
  omega


/-! ### Auxiliary identities -/

lemma lmul_add_left (R R' X : ℤ →₀ ℂ) : lmul (R + R') X = lmul R X + lmul R' X := by
  simp [lmul, map_add]
lemma lmul_smul_left (c : ℂ) (R X : ℤ →₀ ℂ) : lmul (c • R) X = c • lmul R X := by
  simp [lmul, map_smul]
lemma lmul_add_right (R X X' : ℤ →₀ ℂ) : lmul R (X + X') = lmul R X + lmul R X' := by
  simp [lmul, map_add]
lemma lmul_smul_right (c : ℂ) (R X : ℤ →₀ ℂ) : lmul R (c • X) = c • lmul R X := by
  simp [lmul, map_smul]
lemma lmul_zero_left (X : ℤ →₀ ℂ) : lmul 0 X = 0 := by simp [lmul]
lemma lmul_zero_right (X : ℤ →₀ ℂ) : lmul X 0 = 0 := by simp [lmul]

lemma lmul_shift (A Y : ℤ →₀ ℂ) (m : ℤ) : lmul A (shiftL m Y) = shiftL m (lmul A Y) := by
  ext N; rw [lmul_coef, shiftL_apply, lmul_coef]
  apply Finsupp.sum_congr; intro j _; rw [shiftL_apply]; ring_nf

lemma Da_shift (a : ℂ) (m : ℤ) (hm : (m:ℂ) + a = 0) (Z : ℤ →₀ ℂ) :
    MopB a (single 0 1) (shiftL m Z) = shiftL m (MopB 0 (single 0 1) Z) := by
  ext N; rw [MopB_single_left, shiftL_apply, shiftL_apply, MopB_single_left]
  rw [show N - 0 - m = N - m - 0 by ring]; push_cast
  linear_combination (Z (N - m - 0)) * hm

/-- `Dfull(zu)` for `z = R + Kη`, `u = A + Bη`: `D_0(RA) + D_a(RB + AK)η`. -/
lemma C_formula (a : ℂ) (R K A B : ℤ →₀ ℂ) :
    Dfull a (st (witt R + eta K) (witt A + eta B)) =
      witt (MopB 0 (single 0 1) (lmul R A)) +
        eta (MopB a (single 0 1) (lmul R B) + MopB a (single 0 1) (lmul A K)) := by
  simp only [map_add, LinearMap.add_apply, st_ww, st_wI, st_Iw, st_eta_eta, add_zero,
    Dfull_witt, Dfull_eta]
  abel

/-! ### Theorem thm:TPLocDer, `b = -1` -/

/-- `d` is a derivation of the transposed Poisson algebra `W_u(a,-1)`. -/
def IsDerU (a : ℂ) (u : W) (d : W →ₗ[ℂ] W) : Prop :=
  IsDer a (-1) d ∧ ∀ x y, d (dotU u x y) = dotU u (d x) y + dotU u x (d y)

/-- Theorem thm:TPLocDer, `b = -1`: every local derivation of `W_u(a,-1)` is a derivation of
`W_u(a,-1)` (given Theorem thm:LieDer as hypothesis `HDer`). -/
theorem tpLocDer (a : ℂ) (j0 : ℤ) (hj : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → (j0:ℂ) + a ≠ 1 + 2 * i)
    (HDer : ∀ d, IsDer a (-1) d → ∃ (z : W) (ν : ℂ), d = br a (-1) z + ν • DI)
    (u : W) (Δ : W →ₗ[ℂ] W) (hΔ : ∀ x, ∃ d : W →ₗ[ℂ] W, IsDerU a u d ∧ Δ x = d x) :
    IsDerU a u Δ := by
  have hLie : IsDer a (-1) Δ := lieLocDer a HDer Δ (fun x => by
    obtain ⟨d, hd, hx⟩ := hΔ x; exact ⟨d, hd.1, hx⟩)
  refine ⟨hLie, ?_⟩
  obtain ⟨z, ν, hz⟩ := HDer Δ hLie
  subst hz
  apply (der_dotU_iff a ν z u).2
  set A := wpL u; set B := ipL u
  have hu : u = witt A + eta B := decompL u
  -- the data coming from the test elements `v_0`, `v_1`
  have key : ∀ i : ℤ, 0 ≤ i → i ≤ 1 → ∃ (l : ℂ) (w : ℤ →₀ ℂ),
      br a (-1) (eta w) (witt (Pt i)) = 0 ∧
      Dfull a (st z u) - ν • DI u = Dfull a (st (witt (l • Pt i) + eta (l • single j0 1 + w)) u) := by
    intro i hi0 hi1
    obtain ⟨d, ⟨hdL, hdP⟩, hdx⟩ := hΔ (vt i j0)
    obtain ⟨zi, νi, rfl⟩ := HDer d hdL
    have hci := (der_dotU_iff a νi zi u).1 hdP
    have hP : Pt i ≠ 0 := by
      intro h; have := congrArg (fun P : ℤ →₀ ℂ => P i) h; simp [Pt, single_apply] at this
    have hQ : ∀ w, br a (-1) (eta w) (witt (Pt i)) ≠ eta (single j0 1) := by
      intro w hw; apply hj i hi0 (by omega)
      exact lem_test_m_A a i j0 w (by rw [← witt_Pt, hw]; simp [I])
    have hkill : (br a (-1) (witt (wpL (z - zi)) + eta (ipL (z - zi))) + (ν - νi) • DI)
        (witt (Pt i) + eta (single j0 1)) = 0 := by
      rw [← decompL]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, sub_smul]
      have := sub_eq_zero.2 hdx; simp only [vt, LinearMap.add_apply, LinearMap.smul_apply] at this
      linear_combination (norm := module) this
    obtain ⟨hν, l, w, hp, hk, hw⟩ := test_m_D a (ν - νi) (Pt i) (single j0 1) _ _ hP hQ hkill
    refine ⟨l, w, hw, ?_⟩
    have hzz : z - zi = witt (l • Pt i) + eta (l • single j0 1 + w) := by
      rw [decompL (z - zi), hp, hk]
    have hνν : ν = νi := by linear_combination hν
    have : z = zi + (witt (l • Pt i) + eta (l • single j0 1 + w)) := by rw [← hzz]; abel
    rw [this, map_add, LinearMap.add_apply, map_add, hci, hνν]; abel
  obtain ⟨l0, w0, hw0, hC0⟩ := key 0 le_rfl (by norm_num)
  obtain ⟨l1, w1, hw1, hC1⟩ := key 1 (by norm_num) le_rfl
  rw [← sub_eq_zero, hC0]
  rw [hC0] at hC1
  rw [hu] at hC1 ⊢
  simp only [C_formula] at hC1 ⊢
  have hW := congrArg wpL hC1
  have hI := congrArg ipL hC1
  simp only [map_add, wpL_witt, wpL_eta, ipL_witt, ipL_eta, add_zero, zero_add] at hW hI
  set D0 := MopB 0 (single 0 1)
  set Da := MopB a (single 0 1)
  by_cases hA : A = 0
  · -- `A = 0`
    rw [hA] at hI ⊢
    simp only [lmul_zero_right, lmul_zero_left, map_zero, add_zero, zero_add] at hI ⊢
    by_cases hB : B = 0
    · simp [hB, lmul_zero_right]
    have h0 : Da (lmul (l0 • Pt 0 + (-l1) • Pt 1) B) = 0 := by
      rw [lmul_add_left, lmul_smul_left, lmul_smul_left, map_add, map_smul, map_smul,
        lmul_smul_left, lmul_smul_left, map_smul, map_smul] at *
      linear_combination (norm := module) hI
    obtain ⟨e0, -⟩ := test_m_C a l0 (-l1) B hB h0
    simp [e0, lmul_smul_left, lmul_zero_left]
  · -- `A ≠ 0`: first `λ₀ = λ₁ = 0`
    have h0 : D0 (lmul (l0 • Pt 0 + (-l1) • Pt 1) A) = 0 := by
      have := hW
      simp only [lmul_smul_left, map_smul, zero_add] at this
      rw [lmul_add_left, lmul_smul_left, lmul_smul_left, map_add, map_smul, map_smul]
      linear_combination (norm := module) this
    obtain ⟨e0, e1⟩ := test_m_C 0 l0 (-l1) A hA h0
    have e1' : l1 = 0 := by simpa using e1
    subst e0; subst e1'
    simp only [zero_smul, lmul_zero_left, map_zero, zero_add, add_zero] at hI ⊢
    -- now `D_a(Aw₀) = D_a(Aw₁)`
    by_cases hw0z : w0 = 0
    · simp [hw0z, lmul_zero_right]
    by_cases hw1z : w1 = 0
    · rw [hI, hw1z]; simp [lmul_zero_right]
    exfalso
    have hPi : ∀ i, Pt i ≠ 0 := by
      intro i h; have := congrArg (fun P : ℤ →₀ ℂ => P i) h; simp [Pt, single_apply] at this
    rcases kernels_B a (Pt 0) w0 (hPi 0) hw0 with h | ⟨m, hm, κ0, hκ0⟩
    · exact hw0z h
    rcases kernels_B a (Pt 1) w1 (hPi 1) hw1 with h | ⟨m', hm', κ1, hκ1⟩
    · exact hw1z h
    have hmm : m' = m := by exact_mod_cast (by linear_combination hm' - hm : (m':ℂ) = m)
    subst hmm
    have hκ0ne : κ0 ≠ 0 := by intro h; apply hw0z; rw [hκ0, h, zero_smul]
    have e : shiftL m' (κ0 • Pt 0 + (-κ1) • Pt 1) = w0 - w1 := by
      rw [hκ0, hκ1]; ext N
      simp only [shiftL_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Int.reduceAdd, zero_add]
      ring
    have hdiff : Da (lmul A (shiftL m' (κ0 • Pt 0 + (-κ1) • Pt 1))) = 0 := by
      rw [e, show w0 - w1 = w0 + (-1:ℂ) • w1 by simp [sub_eq_add_neg], lmul_add_right,
        lmul_smul_right, map_add, map_smul, hI, neg_one_smul, add_neg_cancel]
    rw [lmul_shift, Da_shift a m' hm', lmul_comm] at hdiff
    have hd0 : D0 (lmul (κ0 • Pt 0 + (-κ1) • Pt 1) A) = 0 := by
      have := congrArg (shiftL (-m')) hdiff
      have inv : ∀ R, shiftL (-m') (shiftL m' R) = R := by intro R; ext N; simp [shiftL_apply]
      rw [inv] at this; rw [this]; ext N; simp [shiftL_apply]
    exact hκ0ne (test_m_C 0 κ0 (-κ1) A hA hd0).1

/-- Theorem thm:2locder for `W_u(a,-1)`: every 2-local derivation of the transposed Poisson
algebra `W_u(a,-1)` is a derivation of it. -/
theorem tp2locder (a : ℂ) (j0 : ℤ) (hj : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → (j0:ℂ) + a ≠ 1 + 2 * i)
    (HDer : ∀ d, IsDer a (-1) d → ∃ (z : W) (ν : ℂ), d = br a (-1) z + ν • DI)
    (u : W) (Δ : W → W) (hΔ : ∀ x y, ∃ d : W →ₗ[ℂ] W, IsDerU a u d ∧ Δ x = d x ∧ Δ y = d y) :
    ∃ g : W →ₗ[ℂ] W, IsDerU a u g ∧ ∀ x, Δ x = g x := by
  obtain ⟨g, hg, hgx⟩ := thm_2locder a j0 hj HDer Δ (fun x y => by
    obtain ⟨d, hd, h1, h2⟩ := hΔ x y; exact ⟨d, hd.1, h1, h2⟩)
  refine ⟨g, tpLocDer a j0 hj HDer u g (fun x => ?_), hgx⟩
  obtain ⟨d, hd, h1, -⟩ := hΔ x x
  exact ⟨d, hd, by rw [← hgx, h1]⟩

end Wab
