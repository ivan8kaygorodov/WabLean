/-
  PART 7: Lemma lem:ann (A), (B), (C) for test elements `x = P + Qη` (`Q ∉ V(P)`).
-/
import WabLean.P7Ker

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

lemma br_witt_eta_MB (a b : ℂ) (p Q : ℤ →₀ ℂ) : br a b (witt p) (eta Q) = - eta (MB a b p Q) := by
  rw [br_antisymm, br_eta_witt_MB]

lemma MB_smul_left (a b c : ℂ) (P k : ℤ →₀ ℂ) : MB a b (c • P) k = c • MB a b P k := by
  rw [map_smul, LinearMap.smul_apply]

/-- `Q ∉ V(P)` survives scaling: if `cQ = M(P)k + O♭(P)` with `c ≠ 0`, then `Q ∈ V(P)`. -/
lemma InV_of_smul (a b c : ℂ) (hc : c ≠ 0) (P Q k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O)
    (h : c • Q = MB a b P k + ipL (O (witt P))) : InV a b P Q := by
  refine ⟨c⁻¹ • k, c⁻¹ • O, IsO_smul a b _ O hO, ?_⟩
  rw [map_smul, LinearMap.smul_apply, map_smul, ← smul_add, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-! ### Lemma lem:ann (A) -/

/-- Lemma lem:ann(A): a derivation killing a test element `x = P + Qη` is `λ ad x + N`,
`N = ad(kη) + O ∈ 𝒩` with `N(P) = 0`. -/
theorem ann_A (a b : ℂ) (HD : HDerG a b) (P Q : ℤ →₀ ℂ) (hP : P ≠ 0) (hQ : ¬ InV a b P Q)
    (d : W →ₗ[ℂ] W) (hd : IsDer a b d) (hx : d (witt P + eta Q) = 0) :
    ∃ (lam : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W), IsO a b O ∧
      (∀ y, d y = lam • br a b (witt P + eta Q) y + br a b (eta k) y + O y) ∧
      MB a b P k + ipL (O (witt P)) = 0 := by
  obtain ⟨p, k, ν, O, hO, hdf⟩ := HD d hd
  obtain ⟨hOI, hOw, -, -⟩ := IsO_props a b O hO
  have hval : d (witt P + eta Q) =
      witt (wb p P) + eta (MB a b P k + ipL (O (witt P)) - MB a b p Q + ν • Q) := by
    rw [map_add, hdf, hdf, dform_witt a b ν p k O hO P, DI_eta, hOI,
      show br a b (witt p + eta k) (eta Q) = - eta (MB a b p Q) by
        rw [map_add, LinearMap.add_apply, br_witt_eta_MB, br_II, add_zero]]
    simp only [map_add, map_sub, map_smul]; abel
  rw [hval] at hx
  have hw := congrArg wpL hx
  have hi := congrArg ipL hx
  simp only [map_add, wpL_witt, wpL_eta, ipL_witt, ipL_eta, add_zero, zero_add, map_zero] at hw hi
  obtain ⟨lam, rfl⟩ := kernels_A a b p P hP (by rw [br_witt_witt, hw, map_zero])
  rw [MB_smul_left] at hi
  have hν : ν = 0 := by
    by_contra hν
    apply hQ
    refine InV_of_smul a b (-ν) (neg_ne_zero.2 hν) P Q (k - lam • Q) O hO ?_
    rw [map_sub, map_smul]; linear_combination (norm := module) -hi
  subst hν
  refine ⟨lam, k - lam • Q, O, hO, fun y => ?_, ?_⟩
  · rw [hdf y]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      zero_smul, add_zero]
    module
  · rw [map_sub, map_smul]; linear_combination (norm := module) hi

/-! ### Lemma lem:ann (B) -/

lemma phiE_Pe (ε : ℤ) (γ : ℂ) (e : ℤ) : phiE ε γ (Pe e) =
    single (ε * e) (γ ^ e) + single (ε * (e+1)) (γ ^ (e+1)) + single (ε * (e+2)) (γ ^ (e+2)) := by
  simp only [Pe, map_add, phiE_single, one_mul]

/-- the Witt part of an automorphism fixing `P_e`: `εφ_{ε,γ}(P_e) = P_e` forces `ε = 1`, `γ = 1`. -/
theorem phi_fix_Pe (ε : ℤ) (γ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (e : ℤ)
    (h : (ε:ℂ) • phiE ε γ (Pe e) = Pe e) : ε = 1 ∧ γ = 1 := by
  rw [phiE_Pe] at h
  rcases hε with rfl | rfl
  · refine ⟨rfl, ?_⟩
    have h0 := congrArg (fun y : ℤ →₀ ℂ => y e) h
    have h1 := congrArg (fun y : ℤ →₀ ℂ => y (e+1)) h
    simp [Pe] at h0 h1
    rw [zpow_add_one₀ hγ, h0, one_mul] at h1
    exact h1
  · exfalso
    by_cases he : e = -1
    · subst he
      have h0 := congrArg (fun y : ℤ →₀ ℂ => y 0) h
      simp [Pe, single_apply] at h0 <;> first | norm_num at h0 | (split_ifs at h0 <;> first | omega | norm_num at h0 | simp_all)
    · have h1 := congrArg (fun y : ℤ →₀ ℂ => y (e+1)) h
      rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.add_apply, single_eq_of_ne' (by omega),
        single_eq_of_ne' (by omega), single_eq_of_ne' (by omega), Pe_apply, if_neg (by omega), if_pos rfl,
        if_neg (by omega)] at h1
      norm_num at h1

/-- Lemma lem:ann(B): an automorphism fixing a test element `x = P_e + Qη` is `id + N`, `N ∈ 𝒩`
with `N(P_e) = 0`. -/
theorem ann_B (a b : ℂ) (HAut : HAutG a b) (e : ℤ) (Q : ℤ →₀ ℂ) (hQ : ¬ InV a b (Pe e) Q)
    (f : W →ₗ[ℂ] W) (hf : IsAutB a b f) (hx : f (witt (Pe e) + eta Q) = witt (Pe e) + eta Q) :
    ∃ (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W), IsO a b O ∧ f = EN a b k O ∧
      MB a b (Pe e) k + ipL (O (witt (Pe e))) = 0 := by
  obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, rfl⟩ := HAut f hf
  have hw := congrArg wpL hx
  simp only [LinearMap.comp_apply, map_add, ENsig_witt a b k O hO, ENsig_eta a b k O hO,
    wpL_of_I _ (sig_eta_I _ _ _ _ _), add_zero, wpL_witt, wpL_eta] at hw
  obtain ⟨rfl, rfl⟩ := phi_fix_Pe ε γ hε hγ e hw
  have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by linear_combination hs)
  subst hs0
  have hval : (EN a b k O ∘ₗ sig 1 0 1 μ) (witt (Pe e) + eta Q) =
      witt (Pe e) + eta (MB a b (Pe e) k + ipL (O (witt (Pe e))) + μ • Q) := by
    rw [LinearMap.comp_apply, map_add, sig_one_witt, sig_one_eta, map_add, map_smul, EN_witt a b k O hO,
      EN_eta a b k O hO]
    simp only [map_add, map_smul]; abel
  rw [hval] at hx
  have hi := congrArg ipL hx
  simp only [map_add, ipL_witt, ipL_eta, zero_add] at hi
  have hμ1 : μ = 1 := by
    by_contra hμ1
    apply hQ
    refine InV_of_smul a b (1 - μ) (sub_ne_zero.2 (Ne.symm hμ1)) (Pe e) Q k O hO ?_
    linear_combination (norm := module) -hi
  subst hμ1
  refine ⟨k, O, hO, LinearMap.ext fun y => by rw [LinearMap.comp_apply, sig_id], ?_⟩
  linear_combination (norm := module) hi

/-! ### Lemma lem:ann (C) -/

lemma Dainv_add' (c : ℂ) (B B' : ℤ →₀ ℂ) : Dainv c (B + B') = Dainv c B + Dainv c B' := by
  ext N; simp only [Dainv_apply, Finsupp.add_apply]; ring

lemma Dainv_single' (c : ℂ) (n : ℤ) (x : ℂ) : Dainv c (single n x) = single n (x / ((n:ℂ) + c)) := by
  ext N; rw [Dainv_apply, single_apply, single_apply]; split_ifs with h <;> simp [h]

lemma ipL_Opow1 (A0 : ℤ) (P : ℤ →₀ ℂ) : ipL (Opow A0 1 (witt P)) = lmul (single (-A0) 1) (DL 0 P) := by
  ext M; rw [ipL_Opow, lmul_single_left, DL_apply]; simp

lemma ipL_Opow2 (A0 : ℤ) (P : ℤ →₀ ℂ) : ipL (Opow A0 2 (witt P)) = lmul (single (-A0) 1) (DL 0 (DL 0 P)) := by
  ext M; rw [ipL_Opow, lmul_single_left, DL_apply, DL_apply]; simp; ring

lemma ipL_Opow3 (A0 : ℤ) (P : ℤ →₀ ℂ) :
    ipL (Opow A0 3 (witt P)) = lmul (single (-A0) 1) (DL 0 (DL 0 (DL 0 P))) := by
  ext M; rw [ipL_Opow, lmul_single_left, DL_apply, DL_apply, DL_apply]; simp; ring

lemma evL0_shift (z : ℂ) (hz : z ≠ 0) (A0 : ℤ) (X : ℤ →₀ ℂ) :
    evL z 0 (lmul (single (-A0) 1) X) = z ^ (-A0) * evL z 0 X := by
  rw [evL0_lmul z hz, evL_single]; simp

lemma evL0_D0 (z : ℂ) (X : ℤ →₀ ℂ) : evL z 0 (DL 0 X) = evL z 1 X := by rw [evL_DL]; ring

lemma MB_b1 (A0 : ℤ) (P k : ℤ →₀ ℂ) : MB (A0:ℂ) 1 P k = DL (A0:ℂ) (lmul P k) := by
  have := DL_lmul 0 (A0:ℂ) P k
  rw [zero_add] at this; rw [this, MB_eq, one_smul]; abel

lemma MB_b2 (A0 : ℤ) (P k : ℤ →₀ ℂ) : lmul P (MB (A0:ℂ) 2 P k) = DL (A0:ℂ) (lmul (lmul P P) k) := by
  have h1 := DL_lmul 0 (A0:ℂ) (lmul P P) k
  have h2 := DL_lmul 0 0 P P
  rw [zero_add] at h1; rw [add_zero] at h2
  rw [h1, h2, MB_eq, lmul_add_right, lmul_smul_right, lmul_add_left,
    lmul_assoc (DL 0 P) P k, lmul_assoc P (DL 0 P) k, lmul_assoc P P (DL (A0:ℂ) k),
    lmul_left_comm (DL 0 P) P k, two_smul]
  abel

/-- `G = D_0^{-1}(P_e D_0^3(P_e))` -/
noncomputable def Gfun (e : ℤ) : ℤ →₀ ℂ := Dainv 0 (lmul (Pe e) (DL 0 (DL 0 (DL 0 (Pe e)))))

section zeta
variable {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0)
include hζ

set_option maxHeartbeats 4000000 in
theorem G_diff (e : ℤ) (he : e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 4) :
    evL ζ 0 (Gfun e) - evL (ζ ^ 2) 0 (Gfun e) ≠ 0 := by
  have h2 := zeta_two hζ
  rcases he with rfl | rfl | rfl | rfl
  · have : evL ζ 0 (Gfun 0) - evL (ζ ^ 2) 0 (Gfun 0) = (-3/2) * (1 + 2 * ζ) := by
      simp only [Gfun, Pe, map_add, lmul_add_left, lmul_add_right, DL_single, lmul_single_single, Dainv_add',
        Dainv_single', evL_single]
      norm_num
      linear_combination ((3/2:ℂ) * ζ ^ 0 + (5/2:ℂ) * ζ ^ 1 + (-1/2:ℂ) * ζ ^ 2 + (1:ℂ) * ζ ^ 3 + (-3:ℂ) * ζ ^ 4 + (2:ℂ) * ζ ^ 5 + (-2:ℂ) * ζ ^ 6) * hζ
    rw [this]; exact mul_ne_zero (by norm_num) h2
  · have : evL ζ 0 (Gfun 1) - evL (ζ ^ 2) 0 (Gfun 1) = (3/2) * (1 + 2 * ζ) := by
      simp only [Gfun, Pe, map_add, lmul_add_left, lmul_add_right, DL_single, lmul_single_single, Dainv_add',
        Dainv_single', evL_single]
      norm_num
      linear_combination ((-3/2:ℂ) * ζ ^ 0 + (-3/2:ℂ) * ζ ^ 1 + (7/2:ℂ) * ζ ^ 2 + (1:ℂ) * ζ ^ 3 + (4:ℂ) * ζ ^ 4 + (2:ℂ) * ζ ^ 5 + (-9/2:ℂ) * ζ ^ 6 + (5/2:ℂ) * ζ ^ 7 + (-7:ℂ) * ζ ^ 8 + (9/2:ℂ) * ζ ^ 9 + (-9/2:ℂ) * ζ ^ 10) * hζ
    rw [this]; exact mul_ne_zero (by norm_num) h2
  · have : evL ζ 0 (Gfun 3) - evL (ζ ^ 2) 0 (Gfun 3) = (-3/2) * (1 + 2 * ζ) := by
      simp only [Gfun, Pe, map_add, lmul_add_left, lmul_add_right, DL_single, lmul_single_single, Dainv_add',
        Dainv_single', evL_single]
      norm_num
      linear_combination ((3/2:ℂ) * ζ ^ 0 + (3/2:ℂ) * ζ ^ 1 + (-3:ℂ) * ζ ^ 2 + (3/2:ℂ) * ζ ^ 3 + (3/2:ℂ) * ζ ^ 4 + (-3:ℂ) * ζ ^ 5 + (6:ℂ) * ζ ^ 6 + (10:ℂ) * ζ ^ 7 + (11:ℂ) * ζ ^ 8 + (3/2:ℂ) * ζ ^ 10 + (-3/2:ℂ) * ζ ^ 11 + (-9/2:ℂ) * ζ ^ 12 + (6:ℂ) * ζ ^ 13 + (-29/2:ℂ) * ζ ^ 14 + (17/2:ℂ) * ζ ^ 15 + (-21:ℂ) * ζ ^ 16 + (25/2:ℂ) * ζ ^ 17 + (-25/2:ℂ) * ζ ^ 18) * hζ
    rw [this]; exact mul_ne_zero (by norm_num) h2
  · have : evL ζ 0 (Gfun 4) - evL (ζ ^ 2) 0 (Gfun 4) = (3/2) * (1 + 2 * ζ) := by
      simp only [Gfun, Pe, map_add, lmul_add_left, lmul_add_right, DL_single, lmul_single_single, Dainv_add',
        Dainv_single', evL_single]
      norm_num
      linear_combination ((-3/2:ℂ) * ζ ^ 0 + (-3/2:ℂ) * ζ ^ 1 + (3:ℂ) * ζ ^ 2 + (-3/2:ℂ) * ζ ^ 3 + (-3/2:ℂ) * ζ ^ 4 + (3:ℂ) * ζ ^ 5 + (-3/2:ℂ) * ζ ^ 6 + (-3/2:ℂ) * ζ ^ 7 + (11:ℂ) * ζ ^ 8 + (23/2:ℂ) * ζ ^ 9 + (18:ℂ) * ζ ^ 10 + (3/2:ℂ) * ζ ^ 11 + (-3/2:ℂ) * ζ ^ 12 + (3/2:ℂ) * ζ ^ 14 + (-3/2:ℂ) * ζ ^ 15 + (-8:ℂ) * ζ ^ 16 + (19/2:ℂ) * ζ ^ 17 + (-45/2:ℂ) * ζ ^ 18 + (13:ℂ) * ζ ^ 19 + (-31:ℂ) * ζ ^ 20 + (18:ℂ) * ζ ^ 21 + (-18:ℂ) * ζ ^ 22) * hζ
    rw [this]; exact mul_ne_zero (by norm_num) h2

set_option maxHeartbeats 1000000 in
theorem E1_diff (e : ℤ) (he : e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 4) :
    evL ζ 1 (Pe e) - evL (ζ ^ 2) 1 (Pe e) ≠ 0 := by
  have h2 := zeta_two hζ
  rcases he with rfl | rfl | rfl | rfl
  · have : evL ζ 1 (Pe 0) - evL (ζ ^ 2) 1 (Pe 0) = -(1 + 2 * ζ) := by
      simp only [Pe, map_add, evL_single]
      norm_num
      linear_combination ((1:ℂ) * ζ ^ 0 + (2:ℂ) * ζ ^ 1 + (-2:ℂ) * ζ ^ 2) * hζ
    rw [this]; exact neg_ne_zero.2 h2
  · have : evL ζ 1 (Pe 1) - evL (ζ ^ 2) 1 (Pe 1) = -(1 + 2 * ζ) := by
      simp only [Pe, map_add, evL_single]
      norm_num
      linear_combination ((1:ℂ) * ζ ^ 0 + (2:ℂ) * ζ ^ 1 + (-2:ℂ) * ζ ^ 2 + (3:ℂ) * ζ ^ 3 + (-3:ℂ) * ζ ^ 4) * hζ
    rw [this]; exact neg_ne_zero.2 h2
  · have : evL ζ 1 (Pe 3) - evL (ζ ^ 2) 1 (Pe 3) = -(1 + 2 * ζ) := by
      simp only [Pe, map_add, evL_single]
      norm_num
      linear_combination ((1:ℂ) * ζ ^ 0 + (1:ℂ) * ζ ^ 1 + (-2:ℂ) * ζ ^ 2 + (4:ℂ) * ζ ^ 3 + (2:ℂ) * ζ ^ 4 + (-1:ℂ) * ζ ^ 5 + (-4:ℂ) * ζ ^ 6 + (5:ℂ) * ζ ^ 7 + (-5:ℂ) * ζ ^ 8) * hζ
    rw [this]; exact neg_ne_zero.2 h2
  · have : evL ζ 1 (Pe 4) - evL (ζ ^ 2) 1 (Pe 4) = -(1 + 2 * ζ) := by
      simp only [Pe, map_add, evL_single]
      norm_num
      linear_combination ((1:ℂ) * ζ ^ 0 + (1:ℂ) * ζ ^ 1 + (-2:ℂ) * ζ ^ 2 + (1:ℂ) * ζ ^ 3 + (5:ℂ) * ζ ^ 4 + (-1:ℂ) * ζ ^ 5 + (2:ℂ) * ζ ^ 6 + (-1:ℂ) * ζ ^ 7 + (-5:ℂ) * ζ ^ 8 + (6:ℂ) * ζ ^ 9 + (-6:ℂ) * ζ ^ 10) * hζ
    rw [this]; exact neg_ne_zero.2 h2
end zeta

lemma H0_zero (e : ℤ) (he : e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 4) :
    lmul (Pe e) (DL 0 (DL 0 (DL 0 (Pe e)))) 0 = 0 := by
  rcases he with rfl | rfl | rfl | rfl <;>
  · simp only [Pe, map_add, lmul_add_left, lmul_add_right, DL_single, lmul_single_single, Finsupp.add_apply,
      single_apply]
    norm_num

/-- if `D_a(Z) = 0`, then `Z = ct^{-a}` and `β Y(z) = c` at every root of `P_e` (evaluation helper) -/
lemma ker_DL_single (A0 : ℤ) (Z : ℤ →₀ ℂ) (h : DL (A0:ℂ) Z = 0) : Z = single (-A0) (Z (-A0)) :=
  DL_ker_eq _ Z h (-A0) (by push_cast; ring)

/-- Lemma lem:ann(C): for `e ∈ {0,1,3,4}`, `𝒩_{P_e} = 0` unless `a ∈ ℤ`, `b ∈ ℤ_{<0}`; in that case
`𝒩_{P_e} = ℂ ad(t^{-a}P_e^{-b}η)`. Here `N = ad(kη) + O` and `N(P) = (M(P)k + O♭(P))η`. -/
theorem ann_C (a b : ℂ) (e : ℤ) (he : e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 4) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W)
    (hO : IsO a b O) (h : MB a b (Pe e) k + ipL (O (witt (Pe e))) = 0) :
    (∀ P, MB a b P k + ipL (O (witt P)) = 0) ∨
    (∃ (A0 : ℤ) (m : ℕ), a = A0 ∧ b = -(m:ℂ) ∧ 1 ≤ m ∧ O = 0 ∧ ∃ κ : ℂ, k = κ • kgen A0 (Pe e) m) := by
  obtain ⟨ζ, hζ⟩ := exists_zeta
  have hz := zeta_ne_zero hζ
  have hz2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hζ2 := zeta_sq_root hζ
  have hPe := Pe_ne_zero e
  rcases hO with rfl | ⟨A0, rfl, hb⟩
  · simp only [LinearMap.zero_apply, map_zero, add_zero] at h
    by_cases hk : k = 0
    · left; intro P; simp [hk]
    obtain ⟨A0, m, rfl, rfl, ρ, rfl⟩ := kernels_C_root a b ζ hz (Pe e) k (Pe_root hζ e) (Pe_simple hζ e) hk h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; left; intro P
      simp only [LinearMap.zero_apply, map_zero, add_zero]
      rw [map_smul, show kgen A0 (Pe e) 0 = kgen A0 P 0 from rfl, MB_kgen, smul_zero]
    · right; exact ⟨A0, m, rfl, rfl, hm, rfl, ρ, rfl⟩
  · left
    rcases hb with ⟨rfl, α, β, rfl⟩ | ⟨rfl, β, rfl⟩ | ⟨rfl, β, rfl⟩
    · -- `b = 0`: `P_e(D_a k + αt^{-a}) + βt^{-a}D_0(P_e) = 0`
      have hform : ∀ P, MB (A0:ℂ) 0 P k + ipL ((α • Opow A0 0 + β • Opow A0 1) (witt P)) =
          lmul P (DL (A0:ℂ) k + α • single (-A0) 1) + β • lmul (single (-A0) 1) (DL 0 P) := by
        intro P
        rw [MB_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul,
          ipL_Opow0, ipL_Opow1, lmul_add_right, lmul_smul_right, zero_smul, add_zero]; abel
      rw [hform] at h
      have hβ : β = 0 := by
        have := congrArg (evL ζ 0) h
        rw [map_add, map_smul, evL0_lmul ζ hz, Pe_root hζ e, zero_mul, zero_add, evL0_shift ζ hz, evL0_D0,
          map_zero, smul_eq_mul] at this
        rcases mul_eq_zero.1 this with h1 | h1
        · exact h1
        · exact absurd h1 (mul_ne_zero (zpow_ne_zero _ hz) (Pe_simple hζ e))
      subst hβ
      rw [zero_smul, add_zero] at h
      have hG := (lmul_eq_zero_iff _ _).1 h
      rcases hG with hG | hG
      · exact absurd hG hPe
      intro P; rw [hform, hG, lmul_zero_right, zero_smul, add_zero]
    · -- `b = 1`
      have hZ : DL (A0:ℂ) (lmul (Pe e) k + β • lmul (single (-A0) 1) (DL 0 (Pe e))) = 0 := by
        rw [map_add, map_smul, DL_shift, ← MB_b1, ← ipL_Opow2, ← map_smul, ← LinearMap.smul_apply]; exact h
      have hZ' := ker_DL_single A0 _ hZ
      set c := (lmul (Pe e) k + β • lmul (single (-A0) 1) (DL 0 (Pe e))) (-A0)
      have ev : ∀ z : ℂ, z ≠ 0 → z ^ 2 + z + 1 = 0 → β * evL z 1 (Pe e) = c := by
        intro z hz' hzr
        have := congrArg (evL z 0) hZ'
        rw [map_add, map_smul, evL0_lmul z hz', Pe_root hzr e, zero_mul, zero_add, evL0_shift z hz', evL0_D0,
          evL_single, smul_eq_mul] at this
        simp only [pow_zero, Int.cast_neg, one_mul] at this
        have hzp : z ^ (-A0) ≠ 0 := zpow_ne_zero _ hz'
        apply mul_right_cancel₀ hzp; linear_combination this
      have e1 := ev ζ hz hζ
      have e2 := ev (ζ ^ 2) hz2 hζ2
      have hβ : β = 0 := by
        have : β * (evL ζ 1 (Pe e) - evL (ζ ^ 2) 1 (Pe e)) = 0 := by linear_combination e1 - e2
        exact (mul_eq_zero.1 this).resolve_right (E1_diff hζ e he)
      subst hβ
      have hc : c = 0 := by rw [← e1, zero_mul]
      rw [hc, zero_smul, add_zero, single_zero] at hZ'
      have hk : k = 0 := ((lmul_eq_zero_iff _ _).1 hZ').resolve_left hPe
      intro P; simp [hk]
    · -- `b = 2`
      have hH0 := H0_zero e he
      set H := lmul (Pe e) (DL 0 (DL 0 (DL 0 (Pe e))))
      have hDG : DL 0 (Gfun e) = H := by
        have := DL_Dainv 0 H; simp only [Int.cast_zero, neg_zero, hH0, single_zero, sub_zero] at this
        exact this
      have hZ : DL (A0:ℂ) (lmul (lmul (Pe e) (Pe e)) k + β • lmul (single (-A0) 1) (Gfun e)) = 0 := by
        have hm := congrArg (lmul (Pe e)) h
        rw [lmul_add_right, MB_b2, LinearMap.smul_apply, map_smul, ipL_Opow3, lmul_smul_right,
          lmul_left_comm, lmul_zero_right] at hm
        rw [map_add, map_smul, DL_shift, hDG]; exact hm
      have hZ' := ker_DL_single A0 _ hZ
      set c := (lmul (lmul (Pe e) (Pe e)) k + β • lmul (single (-A0) 1) (Gfun e)) (-A0)
      have ev : ∀ z : ℂ, z ≠ 0 → z ^ 2 + z + 1 = 0 → β * evL z 0 (Gfun e) = c := by
        intro z hz' hzr
        have := congrArg (evL z 0) hZ'
        rw [map_add, map_smul, evL0_lmul z hz', evL0_lmul z hz', Pe_root hzr e, zero_mul, zero_mul, zero_add,
          evL0_shift z hz', evL_single, smul_eq_mul] at this
        simp only [pow_zero, one_mul] at this
        have hzp : z ^ (-A0) ≠ 0 := zpow_ne_zero _ hz'
        apply mul_right_cancel₀ hzp; linear_combination this
      have e1 := ev ζ hz hζ
      have e2 := ev (ζ ^ 2) hz2 hζ2
      have hβ : β = 0 := by
        have : β * (evL ζ 0 (Gfun e) - evL (ζ ^ 2) 0 (Gfun e)) = 0 := by linear_combination e1 - e2
        exact (mul_eq_zero.1 this).resolve_right (G_diff hζ e he)
      subst hβ
      simp only [zero_smul, LinearMap.zero_apply, map_zero, add_zero] at h
      have hk : k = 0 := by
        by_contra hk
        obtain ⟨A1, m, -, hm, -⟩ := kernels_C_root _ _ ζ hz (Pe e) k (Pe_root hζ e) (Pe_simple hζ e) hk h
        have : ((m + 2 : ℕ) : ℂ) = 0 := by push_cast; linear_combination hm
        exact absurd (Nat.cast_eq_zero.1 this) (by omega)
      intro P; simp [hk]

end Wab
