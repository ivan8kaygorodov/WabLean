/-
  PART 7: Lemma lem:2loc-core (A), (B) for `b ≠ -1`.
-/
import WabLean.P7Ann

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

/-- `Π_i = {t^i(1+t+t²)(α+βt)} = {αP_i + βP_{i+1}}` -/
abbrev InPi3 (i : ℤ) (P : ℤ →₀ ℂ) : Prop := ∃ α β : ℂ, P = α • Pe i + β • Pe (i+1)

/-- `Δ` is a 2-local derivation of `W(a,b)`. -/
def IsTwoLocalDerB (a b : ℂ) (Δ : W → W) : Prop :=
  ∀ x y, ∃ d : W →ₗ[ℂ] W, IsDer a b d ∧ Δ x = d x ∧ Δ y = d y

/-- `Δ` is a 2-local automorphism of `W(a,b)`. -/
def IsTwoLocalAutB (a b : ℂ) (Δ : W → W) : Prop :=
  ∀ x y, ∃ f : W →ₗ[ℂ] W, IsAutB a b f ∧ Δ x = f x ∧ Δ y = f y

/-! ### Laurent-polynomial helpers -/

lemma Pe_at (e j : ℤ) : Pe e j = if e ≤ j ∧ j ≤ e + 2 then 1 else 0 := by
  rw [Pe_apply]
  rcases (show j = e ∨ j = e + 1 ∨ j = e + 2 ∨ (j < e ∨ e + 2 < j) by omega) with rfl | rfl | rfl | h
  · rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; norm_num
  · rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos (by omega)]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num

lemma comb_at (i j : ℤ) (α β : ℂ) : (α • Pe i + β • Pe (i+1)) j =
    α * (if i ≤ j ∧ j ≤ i + 2 then 1 else 0) + β * (if i + 1 ≤ j ∧ j ≤ i + 1 + 2 then 1 else 0) := by
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Pe_at, Pe_at, smul_eq_mul, smul_eq_mul]

lemma Pe_succ (i : ℤ) : Pe (i+1) = lmul (single 1 1) (Pe i) := by
  simp only [Pe, lmul_add_right, lmul_single_single, one_mul]
  rw [show (1:ℤ) + (i + 2) = i + 1 + 2 by ring, show (1:ℤ) + (i + 1) = i + 1 + 1 by ring,
    show (1:ℤ) + i = i + 1 by ring]

lemma lpow_lmul (A B : ℤ →₀ ℂ) (m : ℕ) : lpow (lmul A B) m = lmul (lpow A m) (lpow B m) := by
  induction m with
  | zero => simp [lpow_zero, lmul_single_single]
  | succ m ih =>
    rw [lpow_succ, lpow_succ, lpow_succ, ih, lmul_assoc, lmul_assoc, lmul_left_comm B (lpow A m)]

lemma lpow_single1 (m : ℕ) : lpow (single 1 1) m = single (m:ℤ) 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lpow_succ, ih, lmul_single_single]; push_cast; ring_nf

lemma kgen_succ (A0 : ℤ) (i : ℤ) (m : ℕ) : kgen A0 (Pe (i+1)) m = lmul (single (m:ℤ) 1) (kgen A0 (Pe i) m) := by
  rw [kgen, kgen, Pe_succ, lpow_lmul, lpow_single1, lmul_left_comm]

lemma dtop_smul' (c : ℂ) (hc : c ≠ 0) (X : ℤ →₀ ℂ) (hX : X ≠ 0) : dtop (c • X) = dtop X :=
  dtop_eq _ _ (by rw [Finsupp.smul_apply, smul_eq_mul]; exact mul_ne_zero hc (dtop_spec X hX).1)
    (fun j hj => (dtop_spec X hX).2 j (by intro h; apply hj; rw [Finsupp.smul_apply, h, smul_zero]))

lemma dbot_smul' (c : ℂ) (hc : c ≠ 0) (X : ℤ →₀ ℂ) (hX : X ≠ 0) : dbot (c • X) = dbot X :=
  dbot_eq _ _ (by rw [Finsupp.smul_apply, smul_eq_mul]; exact mul_ne_zero hc (dbot_spec X hX).1)
    (fun j hj => (dbot_spec X hX).2 j (by intro h; apply hj; rw [Finsupp.smul_apply, h, smul_zero]))

lemma dtop_lpow (P : ℤ →₀ ℂ) (hP : P ≠ 0) (m : ℕ) : dtop (lpow P m) = m * dtop P := by
  induction m with
  | zero => rw [lpow_zero, dtop_eq _ 0 (by simp) (fun j hj => by by_contra h; simp [single_apply] at hj; omega)]; simp
  | succ m ih => rw [lpow_succ, dtop_lmul _ _ hP (lpow_ne_zero P hP m), ih]; push_cast; ring

lemma dbot_lpow (P : ℤ →₀ ℂ) (hP : P ≠ 0) (m : ℕ) : dbot (lpow P m) = m * dbot P := by
  induction m with
  | zero => rw [lpow_zero, dbot_eq _ 0 (by simp) (fun j hj => by by_contra h; simp [single_apply] at hj; omega)]; simp
  | succ m ih => rw [lpow_succ, dbot_lmul _ _ hP (lpow_ne_zero P hP m), ih]; push_cast; ring

lemma ev_root_pow {z : ℂ} (hz : z ≠ 0) (P : ℤ →₀ ℂ) (m : ℕ) (hm : m ≠ 0) (h : evL z 0 (lpow P m) = 0) :
    evL z 0 P = 0 := by
  rw [evL0_lpow z hz] at h; exact pow_eq_zero_iff hm |>.1 h

/-- a Laurent polynomial supported in `[i, i+3]` vanishing at `ζ, ζ²` lies in `Π_i`. -/
theorem cubic_root {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) (i : ℤ) (P : ℤ →₀ ℂ)
    (hs : ∀ j, P j ≠ 0 → i ≤ j ∧ j ≤ i + 3) (h1 : evL ζ 0 P = 0) (h2 : evL (ζ ^ 2) 0 P = 0) : InPi3 i P := by
  have hz := zeta_ne_zero hζ
  have hz2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hP : P = single i (P i) + single (i+1) (P (i+1)) + single (i+2) (P (i+2)) + single (i+3) (P (i+3)) := by
    ext j
    simp only [Finsupp.add_apply, single_apply]
    rcases (show j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ (j < i ∨ i + 3 < j) by omega) with rfl | rfl | rfl | rfl | hj
    · simp
    · simp
    · simp
    · simp
    · have : P j = 0 := by by_contra h; have := hs j h; omega
      rw [this, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  set p0 := P i; set p1 := P (i+1); set p2 := P (i+2); set p3 := P (i+3)
  have ev : ∀ z : ℂ, z ≠ 0 → evL z 0 P = z ^ i * (p0 + p1 * z + p2 * z ^ 2 + p3 * z ^ 3) := by
    intro z hz'
    rw [hP]; simp only [map_add, evL_single, pow_zero, one_mul, zpow_add₀ hz', zpow_one]
    rw [show ((2:ℤ)) = ((2:ℕ):ℤ) from rfl, show ((3:ℤ)) = ((3:ℕ):ℤ) from rfl, zpow_natCast, zpow_natCast]; ring
  rw [ev ζ hz] at h1; rw [ev (ζ ^ 2) hz2] at h2
  have hA := (mul_eq_zero.1 h1).resolve_left (zpow_ne_zero _ hz)
  have hB := (mul_eq_zero.1 h2).resolve_left (zpow_ne_zero _ hz2)
  have h12 : (p1 - p2) * (ζ - ζ ^ 2) = 0 := by
    linear_combination hA - hB + (p2 * ζ + p3 * ζ ^ 3) * (ζ - 1) * hζ
  have hp12 : p1 = p2 := by
    have := (mul_eq_zero.1 h12).resolve_right (zeta_ne_sq hζ); linear_combination this
  have hp0 : p0 + p3 = p1 := by
    linear_combination hA - (p1 + p3 * (ζ - 1)) * hζ + ζ ^ 2 * hp12
  refine ⟨p0, p3, ?_⟩
  ext j
  rw [comb_at]
  rcases (show j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ (j < i ∨ i + 3 < j) by omega) with rfl | rfl | rfl | rfl | hj
  · rw [if_pos (by omega), if_neg (by omega)]; ring
  · rw [if_pos (by omega), if_pos (by omega)]; linear_combination -hp0
  · rw [if_pos (by omega), if_pos (by omega)]; rw [show P (i+2) = p2 from rfl, ← hp12]; linear_combination -hp0
  · rw [if_neg (by omega), if_pos (by omega)]; ring
  · have : P j = 0 := by by_contra h; have := hs j h; omega
    rw [this, if_neg (by omega), if_neg (by omega)]; ring

lemma InPi3_supp (i : ℤ) (P : ℤ →₀ ℂ) (h : InPi3 i P) : ∀ j, P j ≠ 0 → i ≤ j ∧ j ≤ i + 3 := by
  obtain ⟨α, β, rfl⟩ := h
  intro j hj
  by_contra hc
  apply hj
  rw [comb_at, if_neg (by omega), if_neg (by omega)]; ring

lemma InPi3_low (i : ℤ) (P : ℤ →₀ ℂ) (h : InPi3 i P) (hP : P ≠ 0) : P i ≠ 0 ∨ P (i+1) ≠ 0 := by
  obtain ⟨α, β, rfl⟩ := h
  by_contra hc
  push Not at hc
  obtain ⟨h0, h1⟩ := hc
  rw [comb_at, if_pos (by omega), if_neg (by omega)] at h0
  rw [comb_at, if_pos (by omega), if_pos (by omega)] at h1
  have hα : α = 0 := by linear_combination h0
  subst hα
  have hβ : β = 0 := by linear_combination h1
  subst hβ
  exact hP (by simp)

/-- `Π_0 ∩ Π_3 = 0` -/
lemma Pi_inter (P : ℤ →₀ ℂ) (h0 : InPi3 0 P) (h3 : InPi3 3 P) : P = 0 := by
  by_contra hP
  have hs := InPi3_supp 3 P h3
  rcases InPi3_low 0 P h0 hP with h | h
  · have := hs 0 h; omega
  · have := hs (0+1) h; omega

lemma Pe_notin (e : ℤ) (he : e = 3 ∨ e = 4) : ¬ InPi3 0 (Pe e) := by
  intro h
  have hs := InPi3_supp 0 _ h
  have : Pe e (e+2) ≠ 0 := by rw [Pe_apply, if_neg (by omega), if_neg (by omega), if_pos rfl]; norm_num
  have := hs _ this; omega

lemma Pe_indep (i : ℤ) (l l' : ℂ) (h : l • Pe i = l' • Pe (i+1)) : l = 0 ∧ l' = 0 := by
  have h0 := congrArg (fun y : ℤ →₀ ℂ => y i) h
  have h3 := congrArg (fun y : ℤ →₀ ℂ => y (i+3)) h
  rw [Finsupp.smul_apply, Finsupp.smul_apply, Pe_at, Pe_at, if_pos (by omega), if_neg (by omega)] at h0
  rw [Finsupp.smul_apply, Finsupp.smul_apply, Pe_at, Pe_at, if_neg (by omega), if_pos (by omega)] at h3
  simp only [smul_eq_mul, mul_one, mul_zero] at h0 h3
  exact ⟨h0, h3.symm⟩

/-! ### The claim in the proof of Lemma lem:2loc-core -/

/-- the claim: if `N ∈ 𝒩_{P_i}`, `N' ∈ 𝒩_{P_{i+1}}` and `N(P) = N'(P) ≠ 0`, then `P ∈ Π_i`
(the paper shows the stronger `P ∈ ℂP_i ∪ ℂP_{i+1}`; `P ∈ Π_i` is what Lemma lem:2loc-core needs). -/
theorem core_claim (a b : ℂ) (hb : b ≠ -1) (i : ℤ) (hi : i = 0 ∨ i = 3) (k k' P : ℤ →₀ ℂ) (O O' : W →ₗ[ℂ] W)
    (hO : IsO a b O) (hO' : IsO a b O') (hN : MB a b (Pe i) k + ipL (O (witt (Pe i))) = 0)
    (hN' : MB a b (Pe (i+1)) k' + ipL (O' (witt (Pe (i+1)))) = 0)
    (heq : MB a b P k + ipL (O (witt P)) = MB a b P k' + ipL (O' (witt P)))
    (hne : MB a b P k + ipL (O (witt P)) ≠ 0) : InPi3 i P := by
  obtain ⟨ζ, hζ⟩ := exists_zeta
  have hz := zeta_ne_zero hζ
  have hz2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have he0 : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 := by omega
  have he1 : i + 1 = 0 ∨ i + 1 = 1 ∨ i + 1 = 3 ∨ i + 1 = 4 := by omega
  rcases ann_C a b i he0 k O hO hN with hz' | ⟨A0, m, rfl, rfl, hm, rfl, κ, rfl⟩
  · exact absurd (hz' P) hne
  rcases ann_C _ _ (i+1) he1 k' O' hO' hN' with hz' | ⟨A1, m1, hA1, hm1, -, rfl, κ', rfl⟩
  · exact absurd (heq.trans (hz' P)) hne
  have hA : A1 = A0 := Int.cast_injective (α := ℂ) hA1.symm
  have hmm : m1 = m := by exact_mod_cast (show (m1:ℂ) = m by linear_combination hm1)
  subst hA; subst hmm
  simp only [LinearMap.zero_apply, map_zero, add_zero] at heq hne
  have hP : P ≠ 0 := by rintro rfl; exact hne (by simp)
  have hk : MB (A1:ℂ) (-(m1:ℂ)) P (κ • kgen A1 (Pe i) m1 - κ' • kgen A1 (Pe (i+1)) m1) = 0 := by
    rw [map_sub, heq, sub_self]
  obtain ⟨ρ, hρ⟩ := (kernels_C_int A1 m1 P _ hP).1 hk
  set X := lpow (Pe i) m1
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℤ →₀ ℂ, Y = single 0 κ - single (m1:ℤ) κ' := ⟨_, rfl⟩
  have hYv : ∀ j, Y j = (single (0:ℤ) κ) j - (single (m1:ℤ) κ') j := fun j => by rw [hYdef, Finsupp.sub_apply]
  have hX : X ≠ 0 := lpow_ne_zero _ (Pe_ne_zero i) m1
  have hLHS : κ • kgen A1 (Pe i) m1 - κ' • kgen A1 (Pe (i+1)) m1 = lmul (single (-A1) 1) (lmul X Y) := by
    rw [hYdef, kgen_succ, kgen, lmul_sub_right, lmul_sub_right]
    rw [show single (0:ℤ) κ = κ • single 0 (1:ℂ) by simp, show single (m1:ℤ) κ' = κ' • single (m1:ℤ) (1:ℂ) by simp,
      lmul_smul_right, lmul_smul_right, lmul_smul_right, lmul_smul_right, lmul_comm X (single 0 1), lmul_one_left,
      lmul_left_comm (single (m1:ℤ) 1) (single (-A1) 1), lmul_comm X (single (m1:ℤ) 1)]
  rw [hLHS, kgen, ← lmul_smul_right] at hρ
  have hXY : lmul X Y = ρ • lpow P m1 := lmul_cancel_left _ _ _ (by simp) hρ
  have hY : Y ≠ 0 := by
    intro hY0
    have c0 := congrArg (fun y : ℤ →₀ ℂ => y 0) hY0
    rw [hYdef] at c0
    simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at c0
    rw [single_eq_same, single_eq_of_ne (by omega), sub_zero] at c0
    subst c0
    exact hne (by rw [zero_smul, map_zero])
  have hρ0 : ρ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hXY
    exact (lmul_ne_zero _ _ hX hY) hXY
  have hPm : lpow P m1 = ρ⁻¹ • lmul X Y := by rw [hXY, smul_smul, inv_mul_cancel₀ hρ0, one_smul]
  have hm0 : m1 ≠ 0 := by omega
  -- roots
  have root : ∀ z : ℂ, z ≠ 0 → z ^ 2 + z + 1 = 0 → evL z 0 P = 0 := by
    intro z hz' hzr
    apply ev_root_pow hz' P m1 hm0
    rw [hPm, map_smul, evL0_lmul z hz', evL0_lpow z hz', Pe_root hzr i, zero_pow hm0, zero_mul, smul_zero]
  -- support
  have hdt : dtop P ≤ i + 3 := by
    have e1 := dtop_lpow P hP m1
    rw [hPm, dtop_smul' _ (inv_ne_zero hρ0) _ (lmul_ne_zero _ _ hX hY), dtop_lmul _ _ hX hY,
      dtop_lpow _ (Pe_ne_zero i), dtop_Pe] at e1
    have hYt : dtop Y ≤ m1 := by
      by_contra hc; push Not at hc
      apply (dtop_spec Y hY).1
      rw [hYv, single_eq_of_ne (by omega), single_eq_of_ne (by omega), sub_zero]
    have hm1' : (0:ℤ) < m1 := by omega
    nlinarith
  have hdb : i ≤ dbot P := by
    have e1 := dbot_lpow P hP m1
    rw [hPm, dbot_smul' _ (inv_ne_zero hρ0) _ (lmul_ne_zero _ _ hX hY), dbot_lmul _ _ hX hY,
      dbot_lpow _ (Pe_ne_zero i), dbot_Pe] at e1
    have hYb : 0 ≤ dbot Y := by
      by_contra hc; push Not at hc
      apply (dbot_spec Y hY).1
      rw [hYv, single_eq_of_ne (by omega), single_eq_of_ne (by omega), sub_zero]
    have hm1' : (0:ℤ) < m1 := by omega
    nlinarith
  exact cubic_root hζ i P (fun j hj => ⟨le_trans hdb ((dbot_spec P hP).2 j hj), le_trans ((dtop_spec P hP).2 j hj) hdt⟩)
    (root ζ hz hζ) (root (ζ ^ 2) hz2 (zeta_sq_root hζ))

/-! ### Lemma lem:2loc-core -/

lemma br_full (a b : ℂ) (A B P Q : ℤ →₀ ℂ) :
    br a b (witt A + eta B) (witt P + eta Q) = witt (wb A P) + eta (MB a b P B - MB a b A Q) := by
  have e1 : br a b (witt A + eta B) = br a b (witt A) + br a b (eta B) := map_add _ _ _
  rw [e1, LinearMap.add_apply, map_add, map_add, br_witt_witt, br_witt_eta_MB,
    br_eta_witt_MB, br_II, map_sub]; abel

lemma N_apply (a b : ℂ) (k P Q : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) :
    br a b (eta k) (witt P + eta Q) + O (witt P + eta Q) = eta (MB a b P k + ipL (O (witt P))) := by
  obtain ⟨hOI, hOw, -, -⟩ := IsO_props a b O hO
  have hOI' : O (witt P) = eta (ipL (O (witt P))) := by
    conv_lhs => rw [decompL (O (witt P))]
    rw [hOw, map_zero, zero_add]
  rw [map_add, map_add, br_eta_witt_MB, br_II, hOI, hOI', map_add]; simp only [ipL_eta]; abel

/-- Lemma lem:2loc-core(A) (`b ≠ -1`). -/
theorem core_A (a b : ℂ) (hb : b ≠ -1) (HD : HDerG a b) (i : ℤ) (hi : i = 0 ∨ i = 3) (Qi Qi1 : ℤ →₀ ℂ)
    (hQi : ¬ InV a b (Pe i) Qi) (hQi1 : ¬ InV a b (Pe (i+1)) Qi1) (Δ : W → W) (hΔ : IsTwoLocalDerB a b Δ)
    (h0 : Δ (witt (Pe i) + eta Qi) = 0) (h1 : Δ (witt (Pe (i+1)) + eta Qi1) = 0) (P Q : ℤ →₀ ℂ) :
    Δ (witt P + eta Q) = 0 ∨ (P ≠ 0 ∧ InPi3 i P) ∨
    (P = 0 ∧ ∃ (A0 : ℤ) (m : ℕ), a = A0 ∧ b = -(m:ℂ) ∧ 1 ≤ m ∧
      ∃ R, R ≠ 0 ∧ InPi3 i R ∧ ∃ c : ℂ, Q = c • kgen A0 R m) := by
  obtain ⟨ζ, hζ⟩ := exists_zeta
  have hz := zeta_ne_zero hζ
  obtain ⟨d, hd, hdx, hdv⟩ := hΔ (witt P + eta Q) (witt (Pe i) + eta Qi)
  obtain ⟨d', hd', hdx', hdv'⟩ := hΔ (witt P + eta Q) (witt (Pe (i+1)) + eta Qi1)
  obtain ⟨l, k, O, hO, hdf, hN⟩ := ann_A a b HD _ _ (Pe_ne_zero i) hQi d hd (by rw [← hdv, h0])
  obtain ⟨l', k', O', hO', hdf', hN'⟩ := ann_A a b HD _ _ (Pe_ne_zero (i+1)) hQi1 d' hd' (by rw [← hdv', h1])
  have ex : d (witt P + eta Q) = l • (witt (wb (Pe i) P) + eta (MB a b P Qi - MB a b (Pe i) Q)) +
      eta (MB a b P k + ipL (O (witt P))) := by
    rw [hdf, br_full, add_assoc, N_apply a b k P Q O hO]
  have ex' : d' (witt P + eta Q) = l' • (witt (wb (Pe (i+1)) P) + eta (MB a b P Qi1 - MB a b (Pe (i+1)) Q)) +
      eta (MB a b P k' + ipL (O' (witt P))) := by
    rw [hdf', br_full, add_assoc, N_apply a b k' P Q O' hO']
  by_cases hΔ0 : Δ (witt P + eta Q) = 0
  · exact Or.inl hΔ0
  right
  by_cases hP : P = 0
  · -- `P = 0`
    subst hP
    right
    have hval : Δ (witt 0 + eta Q) = eta (-(l • MB a b (Pe i) Q)) := by
      rw [hdx, ex]; simp [map_neg, smul_neg]
    have hval' : Δ (witt 0 + eta Q) = eta (-(l' • MB a b (Pe (i+1)) Q)) := by
      rw [hdx', ex']; simp [map_neg, smul_neg]
    set R := l • Pe i - l' • Pe (i+1)
    have hR : MB a b R Q = 0 := by
      have := hval.symm.trans hval'
      have := congrArg ipL this
      simp only [ipL_eta, neg_inj] at this
      simp only [R, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, this, sub_self]
    have hl : l ≠ 0 := by
      intro hl0; apply hΔ0; rw [hval, hl0, zero_smul, neg_zero, map_zero]
    have hR0 : R ≠ 0 := by
      intro h; have := Pe_indep i l l' (sub_eq_zero.1 h); exact hl this.1
    have hQ0 : Q ≠ 0 := by
      intro hq; apply hΔ0; rw [hval, hq, map_zero, smul_zero, neg_zero, map_zero]
    -- a simple root of `R` among `ζ, ζ²`
    have evR1 : ∀ z : ℂ, z ≠ 0 → z ^ 2 + z + 1 = 0 →
        evL z 1 R = z ^ i * (z + 2 * z ^ 2) * (l - l' * z) := by
      intro z hz' hzr
      simp only [R, map_sub, map_smul, smul_eq_mul, evL1_Pe z hz', zpow_add_one₀ hz']
      push_cast
      linear_combination (l * z ^ i * (i:ℂ) - l' * z ^ i * z * ((i:ℂ) + 1)) * hzr
    have evR0 : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → evL z 0 R = 0 := by
      intro z hzr
      simp only [R, map_sub, map_smul, smul_eq_mul, Pe_root hzr, mul_zero, sub_zero]
    have hpick : ∃ z : ℂ, z ≠ 0 ∧ z ^ 2 + z + 1 = 0 ∧ evL z 1 R ≠ 0 := by
      by_cases h1 : l - l' * ζ = 0
      · refine ⟨ζ ^ 2, pow_ne_zero 2 hz, zeta_sq_root hζ, ?_⟩
        rw [evR1 _ (pow_ne_zero 2 hz) (zeta_sq_root hζ)]
        refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (pow_ne_zero 2 hz)) ?_) ?_
        · rw [show ζ ^ 2 + 2 * (ζ ^ 2) ^ 2 = ζ ^ 2 * (1 + 2 * ζ ^ 2) by ring]
          refine mul_ne_zero (pow_ne_zero 2 hz) ?_
          exact zeta_two (zeta_sq_root hζ)
        · intro h2
          have : l' * (ζ - ζ ^ 2) = 0 := by linear_combination h2 - h1
          rcases mul_eq_zero.1 this with h3 | h3
          · subst h3; apply hl; linear_combination h1
          · exact zeta_ne_sq hζ h3
      · refine ⟨ζ, hz, hζ, ?_⟩
        rw [evR1 _ hz hζ]
        refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hz) ?_) h1
        rw [show ζ + 2 * ζ ^ 2 = ζ * (1 + 2 * ζ) by ring]
        exact mul_ne_zero hz (zeta_two hζ)
    obtain ⟨z, hz', hzr, hz1⟩ := hpick
    obtain ⟨A0, m, rfl, rfl, c, rfl⟩ := kernels_C_root a b z hz' R Q (evR0 z hzr) hz1 hQ0 hR
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; exfalso; apply hΔ0
      rw [hval, map_smul, show kgen A0 R 0 = kgen A0 (Pe i) 0 from rfl, MB_kgen]
      simp
    · exact ⟨rfl, A0, m, rfl, rfl, hm, R, hR0, ⟨l, -l', by simp only [R, sub_eq_add_neg, neg_smul]⟩, c, rfl⟩
  · -- `P ≠ 0`
    left
    have hw : wb (l • Pe i - l' • Pe (i+1)) P = 0 := by
      have := congrArg wpL (hdx.symm.trans hdx')
      rw [ex, ex'] at this
      simp only [map_add, map_smul, wpL_witt, wpL_eta, smul_zero, add_zero] at this
      rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, this, sub_self]
    obtain ⟨ν, hν⟩ := kernels_A a b _ P hP (by rw [br_witt_witt, hw, map_zero])
    by_cases hν0 : ν = 0
    · rw [hν0, zero_smul, sub_eq_zero] at hν
      obtain ⟨rfl, rfl⟩ := Pe_indep i l l' hν
      simp only [zero_smul, zero_add] at ex ex'
      have heq : MB a b P k + ipL (O (witt P)) = MB a b P k' + ipL (O' (witt P)) := by
        have := congrArg ipL ((ex.symm.trans hdx.symm).trans (hdx'.trans ex'))
        simpa using this
      have hne : MB a b P k + ipL (O (witt P)) ≠ 0 := by
        intro h; apply hΔ0; rw [hdx, ex, h, map_zero]
      exact ⟨hP, core_claim a b hb i hi k k' P O O' hO hO' hN hN' heq hne⟩
    · refine ⟨hP, ν⁻¹ * l, -(ν⁻¹ * l'), ?_⟩
      have : P = ν⁻¹ • (l • Pe i - l' • Pe (i+1)) := by rw [hν, smul_smul, inv_mul_cancel₀ hν0, one_smul]
      rw [this, smul_sub, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]

/-- Lemma lem:2loc-core(B) (`b ≠ -1`). -/
theorem core_B (a b : ℂ) (hb : b ≠ -1) (HAut : HAutG a b) (i : ℤ) (hi : i = 0 ∨ i = 3) (Qi Qi1 : ℤ →₀ ℂ)
    (hQi : ¬ InV a b (Pe i) Qi) (hQi1 : ¬ InV a b (Pe (i+1)) Qi1) (Δ : W → W) (hΔ : IsTwoLocalAutB a b Δ)
    (h0 : Δ (witt (Pe i) + eta Qi) = witt (Pe i) + eta Qi)
    (h1 : Δ (witt (Pe (i+1)) + eta Qi1) = witt (Pe (i+1)) + eta Qi1) (P Q : ℤ →₀ ℂ)
    (hP : ¬ (P ≠ 0 ∧ InPi3 i P)) : Δ (witt P + eta Q) = witt P + eta Q := by
  obtain ⟨f, hf, hfx, hfv⟩ := hΔ (witt P + eta Q) (witt (Pe i) + eta Qi)
  obtain ⟨f', hf', hfx', hfv'⟩ := hΔ (witt P + eta Q) (witt (Pe (i+1)) + eta Qi1)
  obtain ⟨k, O, hO, rfl, hN⟩ := ann_B a b HAut i Qi hQi f hf (by rw [← hfv, h0])
  obtain ⟨k', O', hO', rfl, hN'⟩ := ann_B a b HAut (i+1) Qi1 hQi1 f' hf' (by rw [← hfv', h1])
  have ex : ∀ (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W), IsO a b O →
      EN a b k O (witt P + eta Q) = witt P + eta Q + eta (MB a b P k + ipL (O (witt P))) := by
    intro k O hO
    rw [map_add, EN_witt a b k O hO, EN_eta a b k O hO]; abel
  rw [hfx, ex k O hO]
  by_contra hne
  have hne' : MB a b P k + ipL (O (witt P)) ≠ 0 := by intro h; apply hne; rw [h, map_zero, add_zero]
  have heq : MB a b P k + ipL (O (witt P)) = MB a b P k' + ipL (O' (witt P)) := by
    have := (hfx.symm.trans hfx').symm
    rw [ex k O hO, ex k' O' hO'] at this
    have := congrArg ipL this
    simp only [map_add, ipL_witt, ipL_eta, zero_add] at this
    linear_combination (norm := module) -this
  have hPi := core_claim a b hb i hi k k' P O O' hO hO' hN hN' heq hne'
  have hP0 : P ≠ 0 := by rintro rfl; apply hne'; simp
  exact hP ⟨hP0, hPi⟩

end Wab
