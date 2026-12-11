/-
  PART 7: Lemma lem:kernels (C) and (D) for arbitrary `a, b`, and the existence of test elements
  (`V(P_e) ≠ ℂ[t^{±1}]`).
-/
import WabLean.P7Ev

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false
set_option linter.unusedVariables false

namespace Wab
open Finsupp Module

/-! ### Extreme coefficients of `M(P)k` (Lemma lem:Mprop(E)) -/

theorem MB_top (a b : ℂ) (P k : ℤ →₀ ℂ) (hP : P ≠ 0) (hk : k ≠ 0) :
    MB a b P k (dtop P + dtop k) = P (dtop P) * k (dtop k) * ((dtop k : ℂ) + a + b * dtop P) := by
  have hPs := (dtop_spec P hP).2; have hks := (dtop_spec k hk).2
  rw [MB_eq, Finsupp.add_apply, Finsupp.smul_apply,
    (lmul_top_le P (DL a k) _ _ hPs (fun j hj => hks j (DL_supp a k j hj))).1,
    (lmul_top_le (DL 0 P) k _ _ (fun j hj => hPs j (DL_supp 0 P j hj)) hks).1, DL_apply, DL_apply, smul_eq_mul]
  ring

theorem MB_bot (a b : ℂ) (P k : ℤ →₀ ℂ) (hP : P ≠ 0) (hk : k ≠ 0) :
    MB a b P k (dbot P + dbot k) = P (dbot P) * k (dbot k) * ((dbot k : ℂ) + a + b * dbot P) := by
  have hPs := (dbot_spec P hP).2; have hks := (dbot_spec k hk).2
  rw [MB_eq, Finsupp.add_apply, Finsupp.smul_apply,
    (lmul_bot_ge P (DL a k) _ _ hPs (fun j hj => hks j (DL_supp a k j hj))).1,
    (lmul_bot_ge (DL 0 P) k _ _ (fun j hj => hPs j (DL_supp 0 P j hj)) hks).1, DL_apply, DL_apply, smul_eq_mul]
  ring

lemma ker_top (a b : ℂ) (P k : ℤ →₀ ℂ) (hP : P ≠ 0) (hk : k ≠ 0) (h : MB a b P k = 0) :
    (dtop k : ℂ) + a + b * dtop P = 0 := by
  have := MB_top a b P k hP hk
  rw [h, Finsupp.coe_zero, Pi.zero_apply] at this
  rcases mul_eq_zero.1 this.symm with h1 | h1
  · exact absurd h1 (mul_ne_zero (dtop_spec P hP).1 (dtop_spec k hk).1)
  · exact h1

/-! ### Powers and the kernel generator `t^{-a}P^{-b}` -/

/-- `P^m` -/
noncomputable def lpow (P : ℤ →₀ ℂ) : ℕ → ℤ →₀ ℂ
  | 0 => single 0 1
  | m+1 => lmul P (lpow P m)

lemma lpow_zero (P : ℤ →₀ ℂ) : lpow P 0 = single 0 1 := rfl
lemma lpow_succ (P : ℤ →₀ ℂ) (m : ℕ) : lpow P (m+1) = lmul P (lpow P m) := rfl

lemma lpow_ne_zero (P : ℤ →₀ ℂ) (hP : P ≠ 0) (m : ℕ) : lpow P m ≠ 0 := by
  induction m with
  | zero => simp [lpow_zero]
  | succ m ih => rw [lpow_succ]; exact lmul_ne_zero _ _ hP ih

lemma lmul_left_comm (P Q X : ℤ →₀ ℂ) : lmul P (lmul Q X) = lmul Q (lmul P X) := by
  rw [← lmul_assoc, lmul_comm P Q, lmul_assoc]

lemma lpow_DL (P : ℤ →₀ ℂ) (m : ℕ) : lmul P (DL 0 (lpow P m)) = (m:ℂ) • lmul (DL 0 P) (lpow P m) := by
  induction m with
  | zero => simp [lpow_zero, DL_single, lmul_zero_right]
  | succ m ih =>
    have hL := DL_lmul 0 0 P (lpow P m); rw [add_zero] at hL
    rw [lpow_succ, hL, lmul_add_right, ih, lmul_smul_right, lmul_left_comm P (DL 0 P)]
    push_cast; rw [add_smul, one_smul]; abel

lemma evL0_lpow (z : ℂ) (hz : z ≠ 0) (P : ℤ →₀ ℂ) (m : ℕ) : evL z 0 (lpow P m) = evL z 0 P ^ m := by
  induction m with
  | zero => simp [lpow_zero, evL_single]
  | succ m ih => rw [lpow_succ, evL0_lmul z hz, ih, pow_succ, mul_comm]

lemma DL_shift (A0 : ℤ) (X : ℤ →₀ ℂ) : DL (A0:ℂ) (lmul (single (-A0) 1) X) = lmul (single (-A0) 1) (DL 0 X) := by
  have := DL_lmul (A0:ℂ) 0 (single (-A0) 1) X
  rw [add_zero, DL_single] at this; rw [this]; simp [lmul_zero_left]

/-- the kernel generator `t^{-A₀}P^m` -/
noncomputable def kgen (A0 : ℤ) (P : ℤ →₀ ℂ) (m : ℕ) : ℤ →₀ ℂ := lmul (single (-A0) 1) (lpow P m)

lemma kgen_ne_zero (A0 : ℤ) (P : ℤ →₀ ℂ) (hP : P ≠ 0) (m : ℕ) : kgen A0 P m ≠ 0 :=
  lmul_ne_zero _ _ (by simp) (lpow_ne_zero P hP m)

theorem MB_kgen (A0 : ℤ) (m : ℕ) (P : ℤ →₀ ℂ) : MB (A0:ℂ) (-(m:ℂ)) P (kgen A0 P m) = 0 := by
  rw [MB_eq, kgen, DL_shift, lmul_left_comm, lpow_DL, lmul_smul_right, lmul_left_comm (DL 0 P), neg_smul]
  abel

/-! ### Lemma lem:kernels(C) -/

/-- Lemma lem:kernels(C), first part: `dim ker M(P) ≤ 1`. -/
theorem ker_dim_le_one (a b : ℂ) (P k k' : ℤ →₀ ℂ) (hP : P ≠ 0) (hk : k ≠ 0) (h : MB a b P k = 0)
    (h' : MB a b P k' = 0) : ∃ ρ : ℂ, k' = ρ • k := by
  set d := dtop k
  have hkd : k d ≠ 0 := (dtop_spec k hk).1
  refine ⟨k' d / k d, ?_⟩
  by_contra hne
  set q := k' - (k' d / k d) • k
  have hq : q ≠ 0 := sub_ne_zero.2 hne
  have hMq : MB a b P q = 0 := by simp only [q, map_sub, map_smul, h, h', smul_zero, sub_zero]
  have hqd : q d = 0 := by
    simp only [q, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; field_simp; ring
  have e1 := ker_top a b P q hP hq hMq
  have e2 := ker_top a b P k hP hk h
  have : dtop q = d := Int.cast_injective (α := ℂ) (by linear_combination e1 - e2)
  exact (dtop_spec q hq).1 (this ▸ hqd)

/-- Lemma lem:kernels(C), second part: if `a ∈ ℤ` and `b ∈ ℤ_{≤0}`, then `ker M(P) = ℂt^{-a}P^{-b}`. -/
theorem kernels_C_int (A0 : ℤ) (m : ℕ) (P k : ℤ →₀ ℂ) (hP : P ≠ 0) :
    MB (A0:ℂ) (-(m:ℂ)) P k = 0 ↔ ∃ ρ : ℂ, k = ρ • kgen A0 P m := by
  constructor
  · intro h
    exact ker_dim_le_one _ _ P (kgen A0 P m) k hP (kgen_ne_zero A0 P hP m) (MB_kgen A0 m P) h
  · rintro ⟨ρ, rfl⟩; rw [map_smul, MB_kgen, smul_zero]

/-- Lemma lem:kernels(C), third part: if `P` has a simple root `z ≠ 0` (`P(z) = 0 ≠ (D_0P)(z)`)
and `ker M(P) ≠ 0`, then `a ∈ ℤ`, `b ∈ ℤ_{≤0}` (and the kernel is `ℂt^{-a}P^{-b}`). -/
theorem kernels_C_root (a b z : ℂ) (hz : z ≠ 0) (R k : ℤ →₀ ℂ) (hR0 : evL z 0 R = 0) (hR1 : evL z 1 R ≠ 0)
    (hk : k ≠ 0) (hM : MB a b R k = 0) :
    ∃ (A0 : ℤ) (m : ℕ), a = A0 ∧ b = -(m:ℂ) ∧ ∃ ρ : ℂ, k = ρ • kgen A0 R m := by
  obtain ⟨m, hm⟩ := ker_root_order a b z hz R k hR0 hR1 hk hM
  have hR : R ≠ 0 := by rintro rfl; simp at hR1
  have e := ker_top a b R k hR hk hM
  have ha : a = ((m * dtop R - dtop k : ℤ) : ℂ) := by push_cast; linear_combination e - (dtop R:ℂ) * hm
  refine ⟨m * dtop R - dtop k, m, ha, hm, ?_⟩
  rw [ha, hm] at hM
  exact (kernels_C_int _ m R k hR).1 hM

/-! ### Lemma lem:kernels(D): `codim im M(P) ≥ wid(P)` -/

/-- the window `ℂ[t^{±1}]_{[lo,hi]}` -/
noncomputable abbrev win (lo hi : ℤ) : Submodule ℂ (ℤ →₀ ℂ) :=
  Finsupp.supported ℂ ℂ (↑(Finset.Icc lo hi) : Set ℤ)

lemma win_finrank (lo hi : ℤ) : finrank ℂ (win lo hi) = (hi + 1 - lo).toNat := by
  rw [(Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) (↑(Finset.Icc lo hi) : Set ℤ)).finrank_eq,
    Module.finrank_finsupp_self, ← Int.card_Icc]
  exact Fintype.card_coe _

instance win_fin (lo hi : ℤ) : FiniteDimensional ℂ (win lo hi) :=
  LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) _).symm

lemma mem_win (lo hi : ℤ) (y : ℤ →₀ ℂ) : y ∈ win lo hi ↔ ∀ j, y j ≠ 0 → lo ≤ j ∧ j ≤ hi := by
  rw [Finsupp.mem_supported]; constructor
  · intro h j hj; have := h (Finsupp.mem_support_iff.2 hj); simpa using this
  · intro h j hj; simpa using h j (Finsupp.mem_support_iff.1 hj)

lemma exists_bound (c : ℂ) : ∃ E : ℕ, ∀ j : ℤ, (E:ℤ) < |j| → (j:ℂ) + c ≠ 0 := by
  by_cases h : ∃ j0 : ℤ, (j0:ℂ) + c = 0
  · obtain ⟨j0, hj0⟩ := h
    refine ⟨j0.natAbs, fun j hj hjc => ?_⟩
    have : j = j0 := Int.cast_injective (α := ℂ) (by linear_combination hjc - hj0)
    subst this; rw [Int.abs_eq_natAbs] at hj; exact lt_irrefl _ hj
  · push Not at h; exact ⟨0, fun j _ => h j⟩

lemma exists_supp_bound (s : Finset (ℤ →₀ ℂ)) : ∃ E : ℕ, ∀ y ∈ s, ∀ j, y j ≠ 0 → |j| ≤ E := by
  refine ⟨s.sup (fun y => y.support.sup Int.natAbs), fun y hy j hj => ?_⟩
  have h1 : j.natAbs ≤ y.support.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hj)
  have h2 : y.support.sup Int.natAbs ≤ s.sup (fun y => y.support.sup Int.natAbs) :=
    Finset.le_sup (f := fun y => y.support.sup Int.natAbs) hy
  rw [Int.abs_eq_natAbs]; exact_mod_cast h1.trans h2

/-- Lemma lem:kernels(D): the image of `M(P)` has codimension at least `wid(P)`: it cannot be
completed to `ℂ[t^{±1}]` by fewer than `wid(P)` vectors. -/
theorem kernels_D (a b : ℂ) (P : ℤ →₀ ℂ) (hP : P ≠ 0) (s : Finset (ℤ →₀ ℂ))
    (hs : (s.card : ℤ) < dtop P - dbot P) :
    LinearMap.range (MB a b P) ⊔ Submodule.span ℂ (s : Set (ℤ →₀ ℂ)) ≠ ⊤ := by
  intro htop
  set m := dbot P
  set n := dtop P
  obtain ⟨E1, hE1⟩ := exists_bound (a + b * n)
  obtain ⟨E2, hE2⟩ := exists_bound (a + b * m)
  obtain ⟨E3, hE3⟩ := exists_supp_bound s
  have hm1 := neg_abs_le m; have hm2 := le_abs_self m
  have hn1 := neg_abs_le n; have hn2 := le_abs_self n
  set E : ℤ := E1 + E2 + E3 + |m| + |n| + 1 with hE
  have hE0 : 0 ≤ (E1:ℤ) := by positivity
  have hE0' : 0 ≤ (E2:ℤ) := by positivity
  have hE0'' : 0 ≤ (E3:ℤ) := by positivity
  have hmn : m ≤ n := dbot_le_dtop P hP
  set Y := win (m - E) (n + E)
  set X := win (-E) E
  have hsY : Submodule.span ℂ (s : Set (ℤ →₀ ℂ)) ≤ Y := by
    rw [Submodule.span_le]; intro y hy; rw [SetLike.mem_coe, mem_win]
    intro j hj
    have h3 := abs_le.1 (hE3 y hy j hj)
    constructor <;> omega
  have key : Y ≤ X.map (MB a b P) ⊔ Submodule.span ℂ (s : Set (ℤ →₀ ℂ)) := by
    intro y hy
    have : y ∈ LinearMap.range (MB a b P) ⊔ Submodule.span ℂ (s : Set (ℤ →₀ ℂ)) := by rw [htop]; trivial
    obtain ⟨z, ⟨k, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 this
    have hMk : MB a b P k ∈ Y := by
      have : MB a b P k = (MB a b P k + u) - u := by abel
      rw [this]; exact Y.sub_mem hy (hsY hu)
    have hkX : k ∈ X := by
      by_cases hk : k = 0
      · rw [hk]; exact X.zero_mem
      rw [mem_win]
      intro j hj
      have htop' : dtop k ≤ E := by
        by_contra hlt; push Not at hlt
        have hne : MB a b P k (n + dtop k) ≠ 0 := by
          rw [MB_top a b P k hP hk]
          refine mul_ne_zero (mul_ne_zero (dtop_spec P hP).1 (dtop_spec k hk).1) ?_
          have := hE1 (dtop k) (lt_of_lt_of_le (by omega) (le_abs_self _))
          rwa [← add_assoc] at this
        have := (mem_win _ _ _).1 hMk _ hne
        omega
      have hbot' : -E ≤ dbot k := by
        by_contra hlt; push Not at hlt
        have hne : MB a b P k (m + dbot k) ≠ 0 := by
          rw [MB_bot a b P k hP hk]
          refine mul_ne_zero (mul_ne_zero (dbot_spec P hP).1 (dbot_spec k hk).1) ?_
          have := hE2 (dbot k) (lt_of_lt_of_le (by omega) (neg_le_abs _))
          rwa [← add_assoc] at this
        have := (mem_win _ _ _).1 hMk _ hne
        omega
      have h1 := (dtop_spec k hk).2 j hj; have h2 := (dbot_spec k hk).2 j hj
      exact ⟨by omega, by omega⟩
    exact Submodule.mem_sup.2 ⟨MB a b P k, ⟨k, hkX, rfl⟩, u, hu, rfl⟩
  have hfin : finrank ℂ Y ≤ finrank ℂ X + s.card := by
    calc finrank ℂ Y ≤ finrank ℂ ↥(X.map (MB a b P) ⊔ Submodule.span ℂ (s : Set (ℤ →₀ ℂ))) :=
          Submodule.finrank_mono key
      _ ≤ finrank ℂ ↥(X.map (MB a b P)) + finrank ℂ ↥(Submodule.span ℂ (s : Set (ℤ →₀ ℂ))) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank ℂ X + s.card := add_le_add (Submodule.finrank_map_le _ _) (finrank_span_finset_le_card s)
  rw [win_finrank, win_finrank] at hfin
  have c1 : (((n + E + 1 - (m - E)).toNat : ℕ) : ℤ) = n + E + 1 - (m - E) := Int.toNat_of_nonneg (by omega)
  have c2 : (((E + 1 - -E).toNat : ℕ) : ℤ) = E + 1 - -E := Int.toNat_of_nonneg (by omega)
  have := (Nat.cast_le (α := ℤ)).2 hfin
  push_cast at this
  omega

/-! ### Test elements exist: `V(P_e) ≠ ℂ[t^{±1}]` -/

lemma Pe_apply (e j : ℤ) : Pe e j = (if j = e then 1 else 0) + (if j = e + 1 then 1 else 0) +
    (if j = e + 2 then 1 else 0) := by
  simp only [Pe, Finsupp.add_apply, single_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

lemma Pe_ne_zero (e : ℤ) : Pe e ≠ 0 := by
  intro h; have := congrArg (fun y : ℤ →₀ ℂ => y e) h
  simp only [Pe_apply, Finsupp.coe_zero, Pi.zero_apply] at this
  simp at this

lemma dtop_eq (R : ℤ →₀ ℂ) (n : ℤ) (h1 : R n ≠ 0) (h2 : ∀ j, R j ≠ 0 → j ≤ n) : dtop R = n := by
  have hR : R ≠ 0 := by rintro rfl; exact h1 rfl
  exact le_antisymm (h2 _ (dtop_spec R hR).1) ((dtop_spec R hR).2 n h1)

lemma dbot_eq (R : ℤ →₀ ℂ) (n : ℤ) (h1 : R n ≠ 0) (h2 : ∀ j, R j ≠ 0 → n ≤ j) : dbot R = n := by
  have hR : R ≠ 0 := by rintro rfl; exact h1 rfl
  exact le_antisymm ((dbot_spec R hR).2 n h1) (h2 _ (dbot_spec R hR).1)

lemma Pe_supp (e j : ℤ) (h : Pe e j ≠ 0) : e ≤ j ∧ j ≤ e + 2 := by
  rw [Pe_apply] at h
  by_contra hc
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h; norm_num at h

lemma dtop_Pe (e : ℤ) : dtop (Pe e) = e + 2 :=
  dtop_eq _ _ (by rw [Pe_apply, if_neg (by omega), if_neg (by omega), if_pos rfl]; norm_num)
    (fun j hj => (Pe_supp e j hj).2)

lemma dbot_Pe (e : ℤ) : dbot (Pe e) = e :=
  dbot_eq _ _ (by rw [Pe_apply, if_pos rfl, if_neg (by omega), if_neg (by omega)]; norm_num)
    (fun j hj => (Pe_supp e j hj).1)

lemma DL_Dainv' (c : ℂ) (hc : ∀ N : ℤ, (N:ℂ) + c ≠ 0) (B : ℤ →₀ ℂ) : DL c (Dainv c B) = B := by
  ext N; rw [DL_apply, Dainv_apply]; field_simp [hc N]

lemma half_nonint : ∀ N : ℤ, (N:ℂ) + 1/2 ≠ 0 := by
  intro N h
  have : ((2 * N + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination 2 * h
  have := Int.cast_eq_zero.1 this
  omega

lemma ipL_Opow (A0 : ℤ) (e : ℕ) (P : ℤ →₀ ℂ) (M : ℤ) :
    ipL (Opow A0 e (witt P)) M = (((M + A0 : ℤ)) : ℂ) ^ e * P (M + A0) := by
  rw [ipL_apply, Opow_coef]

lemma ipL_Opow0 (A0 : ℤ) (P : ℤ →₀ ℂ) : ipL (Opow A0 0 (witt P)) = lmul P (single (-A0) 1) := by
  ext M; rw [ipL_Opow, lmul_comm, lmul_single_left]; simp

/-- `V(P)` lies in `im M'(P) + span s` for some `M' = M_{a',b'}` and a set `s` of at most one vector. -/
theorem InV_sub (a b : ℂ) (P : ℤ →₀ ℂ) : ∃ (a' b' : ℂ) (s : Finset (ℤ →₀ ℂ)), s.card ≤ 1 ∧
    ∀ Y, InV a b P Y → Y ∈ LinearMap.range (MB a' b' P) ⊔ Submodule.span ℂ (s : Set (ℤ →₀ ℂ)) := by
  classical
  by_cases h0 : (∃ A0 : ℤ, a = A0) ∧ b = 0
  · obtain ⟨⟨A0, rfl⟩, rfl⟩ := h0
    refine ⟨1/2, 0, {ipL (Opow A0 1 (witt P))}, by simp, ?_⟩
    rintro Y ⟨k, O, hO, rfl⟩
    have hexpr : ∃ (α β : ℂ), ipL (O (witt P)) = α • lmul P (single (-A0) 1) + β • ipL (Opow A0 1 (witt P)) := by
      rcases hO with rfl | ⟨A1, ha1, hb⟩
      · exact ⟨0, 0, by simp⟩
      have hA : A1 = A0 := Int.cast_injective (α := ℂ) ha1.symm
      subst hA
      rcases hb with ⟨-, α, β, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · refine ⟨α, β, ?_⟩
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul, ipL_Opow0]
      · norm_num at h1
      · norm_num at h1
    obtain ⟨α, β, hab⟩ := hexpr
    rw [hab]
    refine Submodule.mem_sup.2 ⟨MB (A0:ℂ) 0 P k + α • lmul P (single (-A0) 1), ⟨Dainv (1/2) (DL (A0:ℂ) k + α • single (-A0) 1), ?_⟩,
      β • ipL (Opow A0 1 (witt P)), Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), by abel⟩
    rw [MB_eq, MB_eq, DL_Dainv' _ half_nonint, lmul_add_right, lmul_smul_right]; simp
  · refine ⟨a, b, if h : ∃ A0 : ℤ, a = A0 then {ipL (Opow h.choose (if b = 1 then 2 else 3) (witt P))} else ∅,
      by split_ifs <;> simp, ?_⟩
    rintro Y ⟨k, O, hO, rfl⟩
    refine Submodule.add_mem_sup ⟨k, rfl⟩ ?_
    rcases hO with rfl | ⟨A1, ha1, hb⟩
    · simp
    have hex : ∃ A0 : ℤ, a = A0 := ⟨A1, ha1⟩
    have hch : hex.choose = A1 := Int.cast_injective (α := ℂ) (hex.choose_spec.symm.trans ha1)
    rw [dif_pos hex, hch]
    rcases hb with ⟨hb0, -⟩ | ⟨hb1, β, rfl⟩ | ⟨hb2, β, rfl⟩
    · exact absurd ⟨⟨A1, ha1⟩, hb0⟩ h0
    · rw [if_pos hb1, LinearMap.smul_apply, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [if_neg (by rw [hb2]; norm_num), LinearMap.smul_apply, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- test elements exist: for every `a, b, e` there is `Q ∉ V(P_e)` (via Lemma lem:kernels(D)). -/
theorem exists_test (a b : ℂ) (e : ℤ) : ∃ Q : ℤ →₀ ℂ, ¬ InV a b (Pe e) Q := by
  obtain ⟨a', b', s, hs, hsub⟩ := InV_sub a b (Pe e)
  by_contra h
  push Not at h
  apply kernels_D a' b' (Pe e) (Pe_ne_zero e) s (by rw [dtop_Pe, dbot_Pe]; omega)
  rw [eq_top_iff]; intro Y _; exact hsub Y (h Y)

end Wab
