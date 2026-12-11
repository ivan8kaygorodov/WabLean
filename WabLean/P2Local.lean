/-
  PART 2, §6 (Local and 2-local derivations and automorphisms), the case b = -1.
  * Lemma lem:Mprop (A), (B), (E) (top coefficients), the coefficient formula of `[kη, P]`;
  * Lemma lem:kernels (A), (B);
  * Lemma lem:test-m (B), (D);
  * Lemma lem:2locder-core-m and Theorem thm:2locder for W(a,-1):
    every 2-local derivation of W(a,-1) is a derivation, assuming the description
    Der W(a,-1) = {ad z + νD_I} of Theorem thm:LieDer ([kks26, Prop. 20], [tan18]) as a hypothesis.
-/
import WabLean.P2Der
import WabLean.Sequences

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-! ### Coefficient formula and top coefficients (Lemma lem:Mprop (D),(E)) -/

lemma witt_single' (j : ℤ) (c : ℂ) : witt (single j c) = c • L j := by simp [L]

/-- `(M(P)k)_N = Σ_j P_j (N-j+a+bj) k_{N-j}`, `M(P)k η = [kη, P]`. -/
lemma br_eta_witt (a b : ℂ) (k P : ℤ →₀ ℂ) (N : ℤ) :
    (br a b (eta k) (witt P)) (true, N) =
      P.sum (fun j c => c * ((((N - j : ℤ) : ℂ) + a + b * j) * k (N - j))) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, Finsupp.add_apply, hf, hg, Finsupp.sum_add_index']
    · intro j; simp
    · intro j c1 c2; ring
  | single j c =>
    rw [witt_single', map_smul, Finsupp.smul_apply, br_eta_L_true, Finsupp.sum_single_index]
    · simp only [smul_eq_mul]
    · simp

lemma br_eta_witt_false (a b : ℂ) (k P : ℤ →₀ ℂ) (N : ℤ) :
    (br a b (eta k) (witt P)) (false, N) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single j c => rw [witt_single', map_smul, Finsupp.smul_apply, br_eta_L_false, smul_zero]

/-- Lemma lem:Mprop (E), above the top: no terms of degree `> n + d`. -/
lemma top_vanish (a b : ℂ) (k P : ℤ →₀ ℂ) (hk : k ≠ 0) (hP : P ≠ 0) (N : ℤ)
    (hN : P.support.max' (Finsupp.support_nonempty_iff.2 hP) +
      k.support.max' (Finsupp.support_nonempty_iff.2 hk) < N) :
    (br a b (eta k) (witt P)) (true, N) = 0 := by
  rw [br_eta_witt, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro j hj
  have h1 := P.support.le_max' j hj
  have h2 : k (N - j) = 0 := by
    by_contra hc
    have := k.support.le_max' (N - j) (by simpa using hc); omega
  simp [h2]

/-- Lemma lem:Mprop (E), the top coefficient `(d+a+bn)P_n k_d`. -/
lemma top_coef (a b : ℂ) (k P : ℤ →₀ ℂ) (hk : k ≠ 0) (hP : P ≠ 0) :
    let n := P.support.max' (Finsupp.support_nonempty_iff.2 hP)
    let d := k.support.max' (Finsupp.support_nonempty_iff.2 hk)
    (br a b (eta k) (witt P)) (true, n + d) = P n * (((d:ℂ) + a + b * n) * k d) := by
  intro n d
  rw [br_eta_witt, Finsupp.sum, Finset.sum_eq_single n]
  · simp
  · intro j hj hjn
    have h1 := P.support.le_max' j hj
    have h2 : k (n + d - j) = 0 := by
      by_contra hc
      have := k.support.le_max' (n + d - j) (by simpa using hc); omega
    simp [h2]
  · intro h; exact absurd (P.support.max'_mem _) h

/-! ### Lemma lem:Mprop (A), (B) -/

/-- Lemma lem:Mprop (A): `M_c(t^iP) = t^i M_{c-i}(P)` (`b = -1`). -/
theorem Mprop_A (c : ℂ) (i : ℤ) (k P : ℤ →₀ ℂ) :
    br c (-1) (eta k) (st (L i) (witt P)) = st (L i) (br (c - i) (-1) (eta k) (witt P)) := by
  wind k j d => wind P l e => simp [L, brB, stB] <;> coef_tac

noncomputable def shiftL (m : ℤ) (P : ℤ →₀ ℂ) : ℤ →₀ ℂ := Finsupp.mapDomain (fun j => j + m) P

lemma shiftL_apply (m : ℤ) (P : ℤ →₀ ℂ) (N : ℤ) : shiftL m P N = P (N - m) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [shiftL]
  | add f g hf hg => simp only [shiftL, Finsupp.mapDomain_add, Finsupp.add_apply] at hf hg ⊢; rw [hf, hg]
  | single j c =>
    simp only [shiftL, Finsupp.mapDomain_single, single_apply]
    split_ifs <;> first | rfl | (exfalso; omega)

lemma eta_shiftL (m : ℤ) (P : ℤ →₀ ℂ) : eta (shiftL m P) = st (L m) (eta P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [shiftL]
  | add f g hf hg => simp only [shiftL, Finsupp.mapDomain_add, map_add] at hf hg ⊢; rw [hf, hg]
  | single j c => simp [shiftL, L, stB, Finsupp.mapDomain_single, add_comm]

/-- Lemma lem:Mprop (B): if `m + c = 0` then `M_c(P)(t^mX) = t^m M_0(P)X` (`b = -1`). -/
theorem Mprop_B (c : ℂ) (m : ℤ) (hm : (m:ℂ) + c = 0) (X P : ℤ →₀ ℂ) :
    br c (-1) (eta (shiftL m X)) (witt P) = st (L m) (br 0 (-1) (eta X) (witt P)) := by
  have hc : c = -m := by linear_combination hm
  subst hc
  rw [eta_shiftL]
  wind X j d => wind P l e => simp [L, brB, stB] <;> coef_tac

/-- the antisymmetry behind `M_c(P)(t^mP) = 0` for `m + c = 0`. -/
lemma kernel_antisymm (c : ℂ) (m : ℤ) (hm : (m:ℂ) + c = 0) (P Q : ℤ →₀ ℂ) :
    br c (-1) (eta (shiftL m Q)) (witt P) = - br c (-1) (eta (shiftL m P)) (witt Q) := by
  have hc : c = -m := by linear_combination hm
  subst hc
  rw [eta_shiftL, eta_shiftL]
  wind P j d => wind Q l e => simp [L, brB, stB] <;> coef_tac

lemma kernel_self (c : ℂ) (m : ℤ) (hm : (m:ℂ) + c = 0) (P : ℤ →₀ ℂ) :
    br c (-1) (eta (shiftL m P)) (witt P) = 0 := by
  have h := kernel_antisymm c m hm P P
  have h2 : (2:ℂ) • br c (-1) (eta (shiftL m P)) (witt P) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using h2

/-! ### Lemma lem:kernels (B), (A) -/

lemma eta_injective : Function.Injective eta := by
  intro P Q h; ext j
  have key : ∀ R : ℤ →₀ ℂ, (eta R) (true, j) = R j := by
    intro R
    induction R using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single l c => simp [single_apply]
  have := congrArg (fun z : W => z (true, j)) h
  simp only [key] at this; exact this

/-- Lemma lem:kernels (B) (`b = -1`, `a = c`): if `M_c(P)w = 0` (i.e. `[wη, P] = 0` in
`W(c,-1)`) and `P ≠ 0`, then `w = 0`, or `c = -m ∈ ℤ` and `w ∈ ℂ t^{m}P`. -/
theorem kernels_B (c : ℂ) (P w : ℤ →₀ ℂ) (hP : P ≠ 0) (hw : br c (-1) (eta w) (witt P) = 0) :
    w = 0 ∨ ∃ m : ℤ, (m:ℂ) + c = 0 ∧ ∃ κ : ℂ, w = κ • shiftL m P := by
  by_cases hw0 : w = 0
  · exact Or.inl hw0
  right
  set n := P.support.max' (Finsupp.support_nonempty_iff.2 hP)
  set d := w.support.max' (Finsupp.support_nonempty_iff.2 hw0)
  have hPn : P n ≠ 0 := by simpa using P.support.max'_mem (Finsupp.support_nonempty_iff.2 hP)
  have hwd : w d ≠ 0 := by simpa using w.support.max'_mem (Finsupp.support_nonempty_iff.2 hw0)
  have htop := top_coef c (-1) w P hw0 hP
  simp only at htop
  rw [hw] at htop
  simp only [Finsupp.coe_zero, Pi.zero_apply] at htop
  have hdn : (d:ℂ) + c - n = 0 := by
    rcases mul_eq_zero.1 htop.symm with h | h
    · exact absurd h hPn
    rcases mul_eq_zero.1 h with h | h
    · linear_combination h
    · exact absurd h hwd
  set m := d - n
  have hm : (m:ℂ) + c = 0 := by simp only [m]; push_cast; linear_combination hdn
  refine ⟨m, hm, w d / P n, ?_⟩
  set w' := w - (w d / P n) • shiftL m P with hw'
  have hker : br c (-1) (eta w') (witt P) = 0 := by
    simp only [w', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hw,
      kernel_self c m hm P, smul_zero, sub_zero]
  by_contra hne
  have hw'0 : w' ≠ 0 := by intro h; apply hne; rw [← sub_eq_zero]; exact h
  set d' := w'.support.max' (Finsupp.support_nonempty_iff.2 hw'0)
  have hwd' : w' d' ≠ 0 := by simpa using w'.support.max'_mem (Finsupp.support_nonempty_iff.2 hw'0)
  -- support of w' lies in (-∞, d] and w'_d = 0, so d' < d
  have hle : ∀ N, d < N → w' N = 0 := by
    intro N hN
    have h1 : w N = 0 := by
      by_contra hc; have := w.support.le_max' N (by simpa using hc); omega
    have h2 : P (N - m) = 0 := by
      by_contra hc; have := P.support.le_max' (N - m) (by simpa using hc); simp only [m] at this; omega
    simp [w', shiftL_apply, h1, h2]
  have hd0 : w' d = 0 := by
    simp only [w', Finsupp.sub_apply, Finsupp.smul_apply, shiftL_apply, smul_eq_mul]
    rw [show d - m = n by simp only [m]; ring]; field_simp; ring
  have hd'lt : d' < d := by
    rcases lt_trichotomy d' d with h | h | h
    · exact h
    · rw [h] at hwd'; exact absurd hd0 hwd'
    · exact absurd (hle d' h) hwd'
  have htop' := top_coef c (-1) w' P hw'0 hP
  simp only at htop'
  rw [hker] at htop'
  simp only [Finsupp.coe_zero, Pi.zero_apply] at htop'
  have : (d':ℂ) + c - n = 0 := by
    rcases mul_eq_zero.1 htop'.symm with h | h
    · exact absurd h hPn
    rcases mul_eq_zero.1 h with h | h
    · linear_combination h
    · exact absurd h hwd'
  have : (d':ℂ) = d := by linear_combination this - hdn
  have : d' = d := by exact_mod_cast this
  omega

/-- relabelling `L_n ↦ I_n`: the Witt bracket `[p,P] = M_0(P)p`. -/
noncomputable def relab : W →ₗ[ℂ] W := ofB fun | (false, n) => single (true, n) 1 | (true, _) => 0

lemma relab_witt_br (a b : ℂ) (p P : ℤ →₀ ℂ) :
    relab (br a b (witt p) (witt P)) = br 0 (-1) (eta p) (witt P) := by
  wind p j d => wind P l e => simp [relab, brB] <;> coef_tac

/-- Lemma lem:kernels (A): if `[p,P] = 0` and `P ≠ 0` then `p ∈ ℂP`. -/
theorem kernels_A (a b : ℂ) (p P : ℤ →₀ ℂ) (hP : P ≠ 0) (h : br a b (witt p) (witt P) = 0) :
    ∃ κ : ℂ, p = κ • P := by
  have h0 : br 0 (-1) (eta p) (witt P) = 0 := by rw [← relab_witt_br a b, h, map_zero]
  rcases kernels_B 0 P p hP h0 with h1 | ⟨m, hm, κ, hκ⟩
  · exact ⟨0, by simp [h1]⟩
  · have : m = 0 := by exact_mod_cast (by linear_combination hm : (m:ℂ) = 0)
    subst this
    refine ⟨κ, ?_⟩
    rw [hκ]; congr 1; ext N; rw [shiftL_apply, sub_zero]

/-! ### Lemma lem:test-m (B) -/

/-- `P_i = t^i(1+t)`. -/
noncomputable def Pt (i : ℤ) : ℤ →₀ ℂ := single i 1 + single (i+1) 1

/-- Lemma lem:test-m (B), first part: `λP_i - λ'P_{i+1} = 0` forces `λ = λ' = 0`. -/
theorem test_m_B1 (i : ℤ) (l l' : ℂ) (h : l • Pt i - l' • Pt (i+1) = 0) : l = 0 ∧ l' = 0 := by
  have h1 := congrArg (fun P : ℤ →₀ ℂ => P i) h
  have h2 := congrArg (fun P : ℤ →₀ ℂ => P (i+2)) h
  simp [Pt, single_apply] at h1 h2
  constructor
  · simpa [show ¬ (i + 1 + 1 = i) by omega] using h1
  · have : ¬ (i + 1 + 1 = i + 2) → False := by intro hc; apply hc; ring
    by_cases hc : i + 1 + 1 = i + 2
    · simp [hc, show ¬ (i = i + 2) by omega, show ¬ (i + 1 = i + 2) by omega] at h2; simpa using h2
    · exact absurd hc (by omega)

/-- `Π_i = {t^i(1+t)(α+βt)} = span{P_i, P_{i+1}}`. -/
def inPi (i : ℤ) (P : ℤ →₀ ℂ) : Prop := ∃ α β : ℂ, P = α • Pt i + β • Pt (i+1)

/-- Lemma lem:test-m (B), `Π_0 ∩ Π_2 = 0`. -/
theorem test_m_B2 (P : ℤ →₀ ℂ) (h0 : inPi 0 P) (h2 : inPi 2 P) : P = 0 := by
  obtain ⟨α, β, rfl⟩ := h0
  obtain ⟨γ, δ, h⟩ := h2
  have e : ∀ N : ℤ, (α • Pt 0 + β • Pt (0+1)) N = (γ • Pt 2 + δ • Pt (2+1)) N := fun N => by rw [h]
  have e0 := e 0; have e1 := e 1
  simp [Pt, single_apply] at e0 e1
  have hα : α = 0 := by simpa using e0
  have hβ : β = 0 := by subst hα; simpa using e1
  subst hα; subst hβ; simp

/-- Lemma lem:test-m (B), `P_2, P_3 ∉ Π_0`. -/
theorem test_m_B3 : ¬ inPi 0 (Pt 2) ∧ ¬ inPi 0 (Pt 3) := by
  constructor <;> rintro ⟨α, β, h⟩
  · have e3 := congrArg (fun P : ℤ →₀ ℂ => P 3) h
    have e0 := congrArg (fun P : ℤ →₀ ℂ => P 0) h
    have e1 := congrArg (fun P : ℤ →₀ ℂ => P 1) h
    simp [Pt, single_apply] at e0 e1 e3
  · have e4 := congrArg (fun P : ℤ →₀ ℂ => P 4) h
    simp [Pt, single_apply] at e4


/-! ### Decomposition `x = P + Qη` and the parts of brackets -/

noncomputable def wpart (x : W) : ℤ →₀ ℂ :=
  Finsupp.comapDomain (fun j => (false, j)) x (by intro u _ v _ h; simpa using h)
noncomputable def ipart (x : W) : ℤ →₀ ℂ :=
  Finsupp.comapDomain (fun j => (true, j)) x (by intro u _ v _ h; simpa using h)

lemma witt_apply_false (P : ℤ →₀ ℂ) (n : ℤ) : (witt P) (false, n) = P n := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single l c => simp [single_apply]
lemma witt_apply_true (P : ℤ →₀ ℂ) (n : ℤ) : (witt P) (true, n) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single l c => simp [single_apply]
lemma eta_apply_true (P : ℤ →₀ ℂ) (n : ℤ) : (eta P) (true, n) = P n := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single l c => simp [single_apply]
lemma eta_apply_false (P : ℤ →₀ ℂ) (n : ℤ) : (eta P) (false, n) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single l c => simp [single_apply]

lemma decomp (x : W) : x = witt (wpart x) + eta (ipart x) := by
  ext ⟨t, n⟩; rcases t with _ | _ <;>
    simp [witt_apply_false, witt_apply_true, eta_apply_true, eta_apply_false, wpart, ipart] <;> rfl

lemma witt_injective : Function.Injective witt := by
  intro P Q h; ext n
  have := congrArg (fun z : W => z (false, n)) h
  simpa [witt_apply_false] using this

lemma DI_br_ww (a b : ℂ) (p P : ℤ →₀ ℂ) : DI (br a b (witt p) (witt P)) = 0 := by
  wind p i c => wind P j d => simp [brB]
lemma DI_br_wI (a b : ℂ) (p Q : ℤ →₀ ℂ) : DI (br a b (witt p) (eta Q)) = br a b (witt p) (eta Q) := by
  wind p i c => wind Q j d => simp [brB]
lemma DI_br_Iw (a b : ℂ) (k P : ℤ →₀ ℂ) : DI (br a b (eta k) (witt P)) = br a b (eta k) (witt P) := by
  wind k i c => wind P j d => simp [brB]
lemma br_II (a b : ℂ) (k Q : ℤ →₀ ℂ) : br a b (eta k) (eta Q) = 0 := by
  wind k i c => wind Q j d => simp [brB]

lemma witt_Pt (i : ℤ) : witt (Pt i) = L i + L (i+1) := by simp [Pt, L]

/-! ### Lemma lem:test-m (D) -/

/-- Lemma lem:test-m (D): if `d = ad(p+kη) + νD_I` kills `x = P + Qη` with `P ≠ 0` and
`Q ∉ im M_a(P)`, then `ν = 0` and `p + kη = λx + wη` with `M_a(P)w = 0`. -/
theorem test_m_D (a ν : ℂ) (P Q p k : ℤ →₀ ℂ) (hP : P ≠ 0)
    (hQ : ∀ w, br a (-1) (eta w) (witt P) ≠ eta Q)
    (hd : (br a (-1) (witt p + eta k) + ν • DI) (witt P + eta Q) = 0) :
    ν = 0 ∧ ∃ l : ℂ, ∃ w : ℤ →₀ ℂ, p = l • P ∧ k = l • Q + w ∧ br a (-1) (eta w) (witt P) = 0 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, br_II, DI_witt, DI_eta,
    add_zero, zero_add] at hd
  -- Witt part
  have hW : br a (-1) (witt p) (witt P) = 0 := by
    have := congrArg (fun z => z - DI z) hd
    simp only [map_add, map_smul, DI_br_ww, DI_br_wI, DI_br_Iw, DI_eta, map_zero, sub_zero] at this
    rw [← this]; abel
  obtain ⟨l, rfl⟩ := kernels_A a (-1) p P hP hW
  -- I part
  have anti : br a (-1) (witt P) (eta Q) = - br a (-1) (eta Q) (witt P) := br_antisymm _ _ _ _
  simp only [hW, zero_add, map_smul, LinearMap.smul_apply, anti, smul_zero, add_zero, br_self] at hd
  have hk : br a (-1) (eta (k - l • Q)) (witt P) = -ν • eta Q := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    linear_combination (norm := module) hd
  by_cases hν : ν = 0
  · refine ⟨hν, l, k - l • Q, rfl, by abel, ?_⟩
    rw [hk, hν]; simp
  · exfalso
    apply hQ ((-ν)⁻¹ • (k - l • Q))
    rw [map_smul, map_smul, LinearMap.smul_apply, hk, smul_smul,
      inv_mul_cancel₀ (neg_ne_zero.2 hν), one_smul]

/-! ### Lemma lem:2locder-core-m and Theorem thm:2locder (b = -1) -/

/-- `Δ` is a 2-local derivation of `W(a,-1)`. -/
def IsTwoLocalDer (a : ℂ) (Δ : W → W) : Prop :=
  ∀ x y, ∃ d : W →ₗ[ℂ] W, IsDer a (-1) d ∧ Δ x = d x ∧ Δ y = d y

/-- the test elements `v_i = L_i + L_{i+1} + I_{j₀}`. -/
noncomputable def vt (i j0 : ℤ) : W := witt (Pt i) + eta (single j0 1)

/-- A derivation killing `v_i` (given Theorem thm:LieDer for `b = -1` as hypothesis `HDer`). -/
lemma der_kill (a : ℂ) (j0 i : ℤ) (hj0 : (j0:ℂ) + a ≠ 1 + 2 * i)
    (HDer : ∀ d, IsDer a (-1) d → ∃ (z : W) (ν : ℂ), d = br a (-1) z + ν • DI)
    (d : W →ₗ[ℂ] W) (hd : IsDer a (-1) d) (hv : d (vt i j0) = 0) :
    ∃ l : ℂ, ∃ w : ℤ →₀ ℂ, d = br a (-1) (l • vt i j0 + eta w) ∧ br a (-1) (eta w) (witt (Pt i)) = 0 := by
  obtain ⟨z, ν, rfl⟩ := HDer d hd
  have hz := decomp z
  rw [hz] at hv
  have hP : Pt i ≠ 0 := by
    intro h; have := congrArg (fun P : ℤ →₀ ℂ => P i) h; simp [Pt, single_apply] at this
  have hQ : ∀ w, br a (-1) (eta w) (witt (Pt i)) ≠ eta (single j0 1) := by
    intro w hw; apply hj0
    have := lem_test_m_A a i j0 w (by rw [← witt_Pt, hw]; simp [I])
    exact this
  obtain ⟨hν, l, w, hp, hk, hw⟩ := test_m_D a ν (Pt i) (single j0 1) (wpart z) (ipart z) hP hQ hv
  refine ⟨l, w, ?_, hw⟩
  rw [hν, zero_smul, add_zero, hz, hp, hk]
  congr 1; simp only [vt, map_add, map_smul, smul_add]; abel

lemma sub_der (a : ℂ) (d g : W →ₗ[ℂ] W) (hd : IsDer a (-1) d) (hg : IsDer a (-1) g) :
    IsDer a (-1) (d - g) := by
  intro x y; simp only [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, hd x y, hg x y]; abel

lemma shiftL_injective (m : ℤ) : Function.Injective (shiftL m) := by
  intro P Q h; ext n
  have := congrArg (fun R : ℤ →₀ ℂ => R (n + m)) h
  simpa [shiftL_apply] using this

lemma st_L_cancel' (z : W) (j : ℤ) : st (L (-j)) (st (L j) z) = z := by
  rw [← st_assoc]
  have : st (L (-j)) (L j) = L 0 := by simp [L, stB]
  rw [this, st_one]

/-- Lemma lem:2locder-core-m. -/
theorem core_2locder (a : ℂ) (j0 i : ℤ) (hj0 : (j0:ℂ) + a ≠ 1 + 2 * i)
    (hj0' : (j0:ℂ) + a ≠ 1 + 2 * (i + 1))
    (HDer : ∀ d, IsDer a (-1) d → ∃ (z : W) (ν : ℂ), d = br a (-1) z + ν • DI)
    (Δ : W → W) (hΔ : IsTwoLocalDer a Δ) (h0 : Δ (vt i j0) = 0) (h1 : Δ (vt (i+1) j0) = 0)
    (P Q : ℤ →₀ ℂ) :
    Δ (witt P + eta Q) = 0 ∨ (P ≠ 0 ∧ inPi i P) ∨
      (P = 0 ∧ ∃ m : ℤ, (m:ℂ) + a = 0 ∧ ∃ R, inPi i R ∧ Q = shiftL m R) := by
  obtain ⟨d, hd, hdx, hdv⟩ := hΔ (witt P + eta Q) (vt i j0)
  obtain ⟨d', hd', hdx', hdv'⟩ := hΔ (witt P + eta Q) (vt (i+1) j0)
  rw [h0] at hdv; rw [h1] at hdv'
  obtain ⟨l, w, rfl, hw⟩ := der_kill a j0 i hj0 HDer d hd hdv.symm
  obtain ⟨l', w', rfl, hw'⟩ := der_kill a j0 (i+1) (by push_cast; exact hj0') HDer d' hd' hdv'.symm
  have eq : br a (-1) (l • vt i j0 + eta w) (witt P + eta Q) =
      br a (-1) (l' • vt (i+1) j0 + eta w') (witt P + eta Q) := by rw [← hdx, ← hdx']
  set R := l • Pt i - l' • Pt (i+1) with hR
  -- expand the brackets
  have expand : ∀ (l0 : ℂ) (i0 : ℤ) (w0 : ℤ →₀ ℂ), br a (-1) (l0 • vt i0 j0 + eta w0) (witt P + eta Q) =
      l0 • br a (-1) (witt (Pt i0)) (witt P) + l0 • br a (-1) (witt (Pt i0)) (eta Q) +
        l0 • br a (-1) (eta (single j0 1)) (witt P) + br a (-1) (eta w0) (witt P) := by
    intro l0 i0 w0
    simp only [vt, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, br_II, smul_zero, add_zero]
    module
  rw [expand, expand] at eq
  by_cases hP0 : P = 0
  · -- P = 0
    subst hP0
    simp only [map_zero, LinearMap.map_zero₂, map_zero, smul_zero, zero_add, add_zero] at eq
    have hrel : br a (-1) (eta Q) (witt R) = 0 := by
      rw [br_antisymm a (-1) (witt (Pt i)) (eta Q), br_antisymm a (-1) (witt (Pt (i+1))) (eta Q)] at eq
      simp only [hR, map_sub, map_smul]
      linear_combination (norm := module) -eq
    by_cases hR0 : R = 0
    · left
      obtain ⟨hl, -⟩ := test_m_B1 i l l' hR0
      rw [hdx, expand, hl]; simp
    · rcases kernels_B a R Q hR0 hrel with hQ | ⟨m, hm, κ, hκ⟩
      · left; rw [hdx, expand, hQ]; simp
      · right; right
        refine ⟨rfl, m, hm, κ • R, ⟨κ * l, -(κ * l'), ?_⟩, ?_⟩
        · simp only [hR, smul_sub, smul_smul]; module
        · rw [hκ]; ext N; simp [shiftL_apply]
  · -- P ≠ 0: Witt parts
    have hWitt : br a (-1) (witt R) (witt P) = 0 := by
      have := congrArg (fun z => z - DI z) eq
      simp only [map_add, map_smul, DI_br_ww, DI_br_wI, DI_br_Iw, smul_zero, sub_zero, zero_add,
        add_zero] at this
      simp only [hR, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
      have e1 : ∀ z : W, z - DI z = z - DI z := fun _ => rfl
      linear_combination (norm := module) this
    obtain ⟨κ, hκ⟩ := kernels_A a (-1) R P hP0 hWitt
    by_cases hκ0 : κ = 0
    · rw [hκ0, zero_smul] at hκ
      obtain ⟨hl, hl'⟩ := test_m_B1 i l l' hκ
      subst hl; subst hl'
      simp only [zero_smul, zero_add] at eq
      rw [hdx, expand]
      simp only [zero_smul, zero_add]
      -- `M_a(P)w = M_a(P)w'`
      by_cases hw0 : w = 0
      · left; simp [hw0]
      by_cases hw0' : w' = 0
      · left; rw [eq, hw0']; simp
      right; left
      refine ⟨hP0, ?_⟩
      have hPi : Pt i ≠ 0 := by
        intro h; have := congrArg (fun P : ℤ →₀ ℂ => P i) h; simp [Pt, single_apply] at this
      have hPi' : Pt (i+1) ≠ 0 := by
        intro h; have := congrArg (fun P : ℤ →₀ ℂ => P (i+1)) h; simp [Pt, single_apply] at this
      rcases kernels_B a (Pt i) w hPi hw with h | ⟨m, hm, κ1, hκ1⟩
      · exact absurd h hw0
      rcases kernels_B a (Pt (i+1)) w' hPi' hw' with h | ⟨m', hm', κ2, hκ2⟩
      · exact absurd h hw0'
      have hmm : m' = m := by exact_mod_cast (by linear_combination hm' - hm : (m':ℂ) = m)
      subst hmm
      have hκ1ne : κ1 ≠ 0 := by intro h; apply hw0; rw [hκ1, h, zero_smul]
      set X := κ1 • Pt i - κ2 • Pt (i+1)
      have hsh : w - w' = shiftL m' X := by
        rw [hκ1, hκ2]; ext N; simp [X, shiftL_apply]
      have hzero : br a (-1) (eta (w - w')) (witt P) = 0 := by
        simp only [map_sub, LinearMap.sub_apply]; rw [eq, sub_self]
      rw [hsh, Mprop_B a m' hm' X P] at hzero
      have hzero' : br 0 (-1) (eta X) (witt P) = 0 := by
        rw [← st_L_cancel' (br 0 (-1) (eta X) (witt P)) m', hzero, map_zero]
      have hX : X ≠ 0 := by
        intro h; exact hκ1ne (test_m_B1 i κ1 κ2 h).1
      rcases kernels_B 0 P X hP0 hzero' with h | ⟨m3, hm3, κ3, hκ3⟩
      · exact absurd h hX
      have hm30 : m3 = 0 := by exact_mod_cast (by linear_combination hm3 : (m3:ℂ) = 0)
      subst hm30
      have hXP : X = κ3 • P := by rw [hκ3]; ext N; simp [shiftL_apply]
      have hκ3 : κ3 ≠ 0 := by intro h; apply hX; rw [hXP, h, zero_smul]
      refine ⟨κ3⁻¹ * κ1, -(κ3⁻¹ * κ2), ?_⟩
      have : P = κ3⁻¹ • X := by rw [hXP, smul_smul, inv_mul_cancel₀ hκ3, one_smul]
      rw [this]; simp only [X, smul_sub, smul_smul]; module
    · right; left
      refine ⟨hP0, κ⁻¹ * l, -(κ⁻¹ * l'), ?_⟩
      have : P = κ⁻¹ • R := by rw [hκ, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
      rw [this]; simp only [hR, smul_sub, smul_smul]; module

/-- Theorem thm:2locder, `b = -1`: every 2-local derivation of `W(a,-1)` is a derivation
(given Theorem thm:LieDer, `Der W(a,-1) = {ad z + νD_I}`, as hypothesis `HDer`). The test
index `j₀ ∈ {0,1}` with `j₀ + a ∉ {1,3,5,7}` always exists. -/
theorem thm_2locder (a : ℂ) (j0 : ℤ) (hj : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → (j0:ℂ) + a ≠ 1 + 2 * i)
    (HDer : ∀ d, IsDer a (-1) d → ∃ (z : W) (ν : ℂ), d = br a (-1) z + ν • DI)
    (Δ : W → W) (hΔ : IsTwoLocalDer a Δ) :
    ∃ g : W →ₗ[ℂ] W, IsDer a (-1) g ∧ ∀ x, Δ x = g x := by
  obtain ⟨g, hg, hg0, hg1⟩ := hΔ (vt 0 j0) (vt 1 j0)
  refine ⟨g, hg, ?_⟩
  set Δ' : W → W := fun x => Δ x - g x
  have hΔ' : IsTwoLocalDer a Δ' := by
    intro x y
    obtain ⟨d, hd, hx, hy⟩ := hΔ x y
    exact ⟨d - g, sub_der a d g hd hg, by simp [Δ', hx], by simp [Δ', hy]⟩
  have e0 : Δ' (vt 0 j0) = 0 := by simp [Δ', hg0]
  have e1 : Δ' (vt (0+1) j0) = 0 := by simp [Δ', hg1]
  have c0 := core_2locder a j0 0 (hj 0 le_rfl (by norm_num)) (by have := hj 1 (by norm_num) (by norm_num); push_cast at this ⊢; simpa using this)
    HDer Δ' hΔ' e0 e1
  have hPt_ne : ∀ i, Pt i ≠ 0 := by
    intro i h; have := congrArg (fun P : ℤ →₀ ℂ => P i) h; simp [Pt, single_apply] at this
  have e2 : Δ' (vt 2 j0) = 0 := by
    rcases c0 (Pt 2) (single j0 1) with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h test_m_B3.1
    · exact absurd h (hPt_ne 2)
  have e3 : Δ' (vt (2+1) j0) = 0 := by
    rcases c0 (Pt 3) (single j0 1) with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h test_m_B3.2
    · exact absurd h (hPt_ne 3)
  have c2 := core_2locder a j0 2 (by have := hj 2 (by norm_num) (by norm_num); simpa using this)
    (by have := hj 3 (by norm_num) (by norm_num); push_cast at this ⊢; norm_num at this ⊢; exact this)
    HDer Δ' hΔ' e2 e3
  intro x
  rw [decomp x]
  have hzero : Δ' (witt (wpart x) + eta (ipart x)) = 0 := by
    rcases c0 (wpart x) (ipart x) with h | ⟨hP, hP0⟩ | ⟨hP, m, hm, R0, hR0, hQ0⟩
    · exact h
    · rcases c2 (wpart x) (ipart x) with h | ⟨-, hP2⟩ | ⟨hP', -⟩
      · exact h
      · exact absurd (test_m_B2 _ hP0 hP2) hP
      · exact absurd hP' hP
    · rcases c2 (wpart x) (ipart x) with h | ⟨hP', -⟩ | ⟨-, m', hm', R2, hR2, hQ2⟩
      · exact h
      · exact absurd hP hP'
      · have hmm : m' = m := by exact_mod_cast (by linear_combination hm' - hm : (m':ℂ) = m)
        subst hmm
        have hR : R0 = R2 := shiftL_injective m' (hQ0.symm.trans hQ2)
        subst hR
        have : R0 = 0 := test_m_B2 R0 hR0 hR2
        rw [hP, hQ0, this]
        obtain ⟨d, -, hd, -⟩ := hΔ' 0 0
        have : shiftL m' 0 = 0 := by ext N; simp [shiftL_apply]
        simp only [map_zero, this, add_zero]; rw [hd, map_zero]
  have := hzero; simp only [Δ'] at this
  exact sub_eq_zero.1 this

end Wab
