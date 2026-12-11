/-
  PART 7: Theorems thm:TPLocDer and thm:TPLocAut for `b ≠ -1`: the products `·_B`, `⋆_B` (`b = 1`)
  and `∘_w` (`b = 1`, `a ∈ ℤ`).
-/
import WabLean.P7TwoLoc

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

/-- `d` is a derivation of `(W(a,b), [ , ], mul)` -/
def IsDerM (a b : ℂ) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) (d : W →ₗ[ℂ] W) : Prop :=
  IsDer a b d ∧ ∀ x y, d (mul x y) = mul (d x) y + mul x (d y)

/-- `f` is an automorphism of `(W(a,b), [ , ], mul)` -/
def IsAutM (a b : ℂ) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) (f : W →ₗ[ℂ] W) : Prop :=
  IsAutB a b f ∧ ∀ x y, f (mul x y) = mul (f x) (f y)

/-- the normal form `ad(p + kη) + νD_I + O` of a derivation -/
noncomputable def dNF (a b ν : ℂ) (p k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  br a b (witt p + eta k) + ν • DI + O

lemma dNF_of (a b : ℂ) (d : W →ₗ[ℂ] W) (p k : ℤ →₀ ℂ) (ν : ℂ) (O : W →ₗ[ℂ] W)
    (h : ∀ x, d x = br a b (witt p + eta k) x + ν • DI x + O x) : d = dNF a b ν p k O :=
  LinearMap.ext fun x => by rw [h]; simp [dNF]

lemma dNF_sub (a b ν ν' : ℂ) (p k p' k' : ℤ →₀ ℂ) (O O' : W →ₗ[ℂ] W) :
    dNF a b ν p k O - dNF a b ν' p' k' O' = dNF a b (ν - ν') (p - p') (k - k') (O - O') := by
  apply LinearMap.ext; intro x
  simp only [dNF, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_add, sub_smul]
  abel

lemma IsO_sub' (a b : ℂ) (O O' : W →ₗ[ℂ] W) (h : IsO a b O) (h' : IsO a b O') : IsO a b (O - O') := by
  have e : O - O' = O + (-1:ℂ) • O' := LinearMap.ext fun x => by simp [sub_eq_add_neg]
  rw [e]; exact IsO_add a b _ _ h (IsO_smul a b _ _ h')

lemma dNF_witt_wp (a b ν : ℂ) (p k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (P : ℤ →₀ ℂ) :
    wpL (dNF a b ν p k O (witt P)) = wb p P := by
  simp only [dNF, LinearMap.add_apply, LinearMap.smul_apply]
  rw [dform_witt a b ν p k O hO P, map_add, wpL_witt, wpL_eta, add_zero]

lemma dNF_eta (a b ν : ℂ) (p k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (Q : ℤ →₀ ℂ) :
    dNF a b ν p k O (eta Q) = eta (-MB a b p Q + ν • Q) := by
  obtain ⟨hOI, -, -, -⟩ := IsO_props a b O hO
  simp only [dNF, LinearMap.add_apply, LinearMap.smul_apply, DI_eta, hOI, add_zero]
  rw [show br a b (witt p + eta k) (eta Q) = -eta (MB a b p Q) by
    rw [map_add, LinearMap.add_apply, br_witt_eta_MB, br_II, add_zero]]
  simp only [map_add, map_neg, map_smul]

lemma wb_zero_of (q : ℤ →₀ ℂ) (h : ∀ n, wb q (single n 1) = 0) : q = 0 := by
  ext i
  have c0 := wbv_coef q 0 0 i
  have c1 := wbv_coef q 0 1 i
  rw [h, lmul_zero_left] at c0 c1
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, Finsupp.add_apply] at c0 c1 ⊢
  push_cast at c0 c1
  linear_combination c1 - c0

lemma annform_wp (a b lam : ℂ) (A B k' : ℤ →₀ ℂ) (O' : W →ₗ[ℂ] W) (hO' : IsO a b O') (S : ℤ →₀ ℂ) :
    wpL (lam • br a b (witt A + eta B) (witt S) + br a b (eta k') (witt S) + O' (witt S)) = lam • wb A S := by
  obtain ⟨-, hOw, -, -⟩ := IsO_props a b O' hO'
  rw [map_add, map_add, hOw, br_eta_witt_MB, wpL_eta, map_smul, map_add, LinearMap.add_apply, br_witt_witt,
    br_eta_witt_MB, map_add, wpL_witt, wpL_eta]; simp

lemma annform_ip (a b lam : ℂ) (A B k' : ℤ →₀ ℂ) (O' : W →ₗ[ℂ] W) (hO' : IsO a b O') (Q : ℤ →₀ ℂ) :
    ipL (lam • br a b (witt A + eta B) (eta Q) + br a b (eta k') (eta Q) + O' (eta Q)) = -(lam • MB a b A Q) := by
  obtain ⟨hOI, -, -, -⟩ := IsO_props a b O' hO'
  rw [hOI, br_II, add_zero, add_zero, show br a b (witt A + eta B) (eta Q) = -eta (MB a b A Q) by
    rw [map_add, LinearMap.add_apply, br_witt_eta_MB, br_II, add_zero]]
  simp

/-! ### `L_c(p,ν)` and the test polynomials -/

lemma LcL_split (a c ν lam : ℂ) (p q B : ℤ →₀ ℂ) :
    LcL a c ν (p + lam • q) B = LcL a c ν p B + lam • LcL a c 0 q B := by
  simp only [LcL, lmul_add_left, lmul_smul_left, map_add, map_smul, zero_smul, sub_zero, smul_add]
  rw [smul_comm lam c]; abel

lemma Pe_shift (e : ℤ) : Pe e = lmul (single e 1) (Pe 0) := by
  simp only [Pe, lmul_add_right, lmul_single_single, one_mul, add_zero, zero_add]

lemma DL0_shift (e : ℤ) (X : ℤ →₀ ℂ) : DL 0 (lmul (single e 1) X) = lmul (single e 1) (DL 0 X + (e:ℂ) • X) := by
  have := DL_lmul 0 0 (single e 1) X
  rw [add_zero, DL_single] at this
  rw [this, lmul_add_right, lmul_smul_right, show single e (((e:ℂ) + 0) * 1) = (e:ℂ) • single e (1:ℂ) by simp,
    lmul_smul_left]; abel

lemma LcL_Pe (a c : ℂ) (B : ℤ →₀ ℂ) (e : ℤ) :
    LcL a c 0 (Pe e) B = lmul (single e 1) (LcL a c 0 (Pe 0) B + (e:ℂ) • (c • lmul (Pe 0) B)) := by
  rw [Pe_shift e]
  simp only [LcL, DL0_shift, lmul_assoc, lmul_add_left, lmul_add_right, lmul_smul_left, lmul_smul_right,
    zero_smul, sub_zero, smul_add]
  rw [smul_comm (e:ℂ) c]; abel

/-- Theorem thm:TPLocDer for products with the criterion "`d` is a derivation iff `L_c(p,ν) = 0`"
(this covers `·_B` with `c = b + 2` and `⋆_B` with `c = 2`). -/
theorem tpLocDer_gen (a b c : ℂ) (B : ℤ →₀ ℂ) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) (HD : HDerG a b)
    (crit : ∀ (p k : ℤ →₀ ℂ) (ν : ℂ) (O : W →ₗ[ℂ] W), IsO a b O →
      ((∀ x y, dNF a b ν p k O (mul x y) = mul (dNF a b ν p k O x) y + mul x (dNF a b ν p k O y)) ↔
        LcL a c ν p B = 0))
    (Δ : W →ₗ[ℂ] W) (hΔ : ∀ x, ∃ d, IsDerM a b mul d ∧ Δ x = d x) : IsDerM a b mul Δ := by
  have hLie : IsDer a b Δ := lieLocDerB a b HD Δ (fun x => by
    obtain ⟨d, hd, hx⟩ := hΔ x; exact ⟨d, hd.1, hx⟩)
  obtain ⟨p, k, ν, O, hO, hΔf⟩ := HD Δ hLie
  have hΔe := dNF_of a b Δ p k ν O hΔf
  refine ⟨hLie, ?_⟩
  rw [hΔe]
  refine (crit p k ν O hO).2 ?_
  choose Qt hQt using exists_test a b
  have step : ∀ e : ℤ, ∃ lam : ℂ, LcL a c ν p B = lam • LcL a c 0 (Pe e) B := by
    intro e
    obtain ⟨d, ⟨hdL, hdM⟩, hx⟩ := hΔ (witt (Pe e) + eta (Qt e))
    obtain ⟨pe, ke, νe, Oe, hOe, hdf⟩ := HD d hdL
    have hde := dNF_of a b d pe ke νe Oe hdf
    have hcrit := (crit pe ke νe Oe hOe).1 (by rw [← hde]; exact hdM)
    obtain ⟨lam, k', O', hO', hform, -⟩ := ann_A a b HD (Pe e) (Qt e) (Pe_ne_zero e) (hQt e) (Δ - d)
      (isDerB_sub a b _ _ hLie hdL) (by rw [LinearMap.sub_apply, hx, sub_self])
    have hp : p - pe - lam • Pe e = 0 := by
      apply wb_zero_of; intro n
      have h1 := congrArg wpL (hform (witt (single n 1)))
      rw [annform_wp a b lam _ _ k' O' hO', LinearMap.sub_apply, map_sub, hΔe, hde, dNF_witt_wp a b ν p k O hO,
        dNF_witt_wp a b νe pe ke Oe hOe] at h1
      rw [map_sub, map_sub, map_smul, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, h1, sub_self]
    have hν : ν = νe := by
      have h1 := congrArg ipL (hform (eta (single 0 1)))
      rw [annform_ip a b lam _ _ k' O' hO', LinearMap.sub_apply, map_sub, hΔe, hde, dNF_eta a b ν p k O hO,
        dNF_eta a b νe pe ke Oe hOe, ipL_eta, ipL_eta] at h1
      have hq : MB a b (p - pe - lam • Pe e) (single 0 1) = 0 := by rw [hp, map_zero, LinearMap.zero_apply]
      rw [map_sub, map_sub, map_smul, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply] at hq
      have h2 : (ν - νe) • (single (0:ℤ) (1:ℂ)) = 0 := by
        rw [sub_smul]; linear_combination (norm := module) h1 + hq
      have := congrArg (fun y : ℤ →₀ ℂ => y 0) h2
      simp only [Finsupp.smul_apply, single_eq_same, smul_eq_mul, mul_one, Finsupp.coe_zero, Pi.zero_apply] at this
      linear_combination this
    subst hν
    have hpe : p = pe + lam • Pe e := by linear_combination (norm := module) hp
    refine ⟨lam, ?_⟩
    rw [hpe, LcL_split, hcrit, zero_add]
  obtain ⟨l0, h0⟩ := step 0
  obtain ⟨l1, h1⟩ := step 1
  obtain ⟨l2, h2⟩ := step 2
  set Y := LcL a c ν p B
  set Z0 := LcL a c 0 (Pe 0) B
  set Wc := c • lmul (Pe 0) B
  by_contra hY
  have hl : ∀ l : ℂ, ∀ e : ℤ, Y = l • LcL a c 0 (Pe e) B → l ≠ 0 := by
    rintro l e h rfl; exact hY (by rw [h, zero_smul])
  have u : ∀ (e : ℤ) (l : ℂ), Y = l • LcL a c 0 (Pe e) B →
      lmul (single (-e) 1) Y = l • (Z0 + (e:ℂ) • Wc) := by
    intro e l h
    rw [h, LcL_Pe, lmul_smul_right, ← lmul_assoc, lmul_single_single, neg_add_cancel, one_mul, lmul_one_left]
  have u0 := u 0 l0 h0
  have u1 := u 1 l1 h1
  have u2 := u 2 l2 h2
  have hl0 := hl l0 0 h0
  have hl1 := hl l1 1 h1
  have hl2 := hl l2 2 h2
  simp only [neg_zero, lmul_one_left, Int.cast_zero, zero_smul, add_zero] at u0
  push_cast at u1 u2
  have key : lmul Y (l2⁻¹ • single (-2) 1 - (2 * l1⁻¹) • single (-1) 1 + l0⁻¹ • single 0 1) = 0 := by
    rw [lmul_add_right, lmul_sub_right, lmul_smul_right, lmul_smul_right, lmul_smul_right, lmul_comm Y,
      lmul_comm Y, lmul_comm Y, show (-2:ℤ) = -(2:ℤ) from rfl, show (-1:ℤ) = -(1:ℤ) from rfl]
    push_cast at u1 u2 ⊢
    have e2 : ∀ X : ℤ →₀ ℂ, l2⁻¹ • (l2 • X) = X := fun X => by rw [smul_smul, inv_mul_cancel₀ hl2, one_smul]
    have e1 : ∀ X : ℤ →₀ ℂ, (2 * l1⁻¹) • (l1 • X) = (2:ℂ) • X := fun X => by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hl1, mul_one]
    have e0 : ∀ X : ℤ →₀ ℂ, l0⁻¹ • (l0 • X) = X := fun X => by rw [smul_smul, inv_mul_cancel₀ hl0, one_smul]
    rw [u2, u1, lmul_one_left, u0, e2, e1, e0]
    module
  rcases (lmul_eq_zero_iff _ _).1 key with h | h
  · exact hY h
  · have := congrArg (fun y : ℤ →₀ ℂ => y 0) h
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, single_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at this
    norm_num at this
    exact hl0 this

/-! ### The criteria for `·_B` and `⋆_B` -/

lemma Tvv_zero (b : ℂ) : Tvv b 0 = 0 := by
  apply LinearMap.ext; intro x; simp [Tvv]
lemma Rpr_zero (b : ℂ) : Rpr b 0 = 0 := by
  apply LinearMap.ext; intro x; simp [Rpr]

lemma O_hyps (a b : ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) :
    (∀ x, O (DI x) = 0) ∧ (∀ x, DI (O x) = O x) := by
  obtain ⟨hOI, hOw, -, -⟩ := IsO_props a b O hO
  refine ⟨fun x => by rw [DI_eq_eta, hOI], fun x => ?_⟩
  rw [DI_eq_eta]; conv_rhs => rw [decompL (O x), hOw, map_zero, zero_add]

lemma eta_eq_zero (Y : ℤ →₀ ℂ) : eta Y = 0 ↔ Y = 0 := by
  constructor
  · intro h; have := congrArg ipL h; rwa [ipL_eta, map_zero] at this
  · rintro rfl; exact map_zero _

/-- Corollary cor:TPdelta(A)(i), `b ≠ -1`: a derivation `ad(p+kη) + νD_I + O` of `W(a,b)` is a
derivation of `(W(a,b), ·_B)` iff `L_{b+2}(p,ν) = 0` (via Theorem thm:TPQDer(A)). -/
theorem crit_dotB (a b : ℂ) (B : ℤ →₀ ℂ) (p k : ℤ →₀ ℂ) (ν : ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) :
    (∀ x y, dNF a b ν p k O (dotB B x y) = dotB B (dNF a b ν p k O x) y + dotB B x (dNF a b ν p k O y)) ↔
      LcL a (b + 2) ν p B = 0 := by
  obtain ⟨hO1, hO2⟩ := O_hyps a b O hO
  have := TPQDer_A_iff a b ν p k 0 0 0 B O 0 0 hO1 hO2 (by simp) (by simp)
  have eD : br a b (witt p + eta k) + ν • DI + O + Tvv b 0 + (1 - b) • st (eta 0) + 0 = dNF a b ν p k O := by
    simp [Tvv_zero, dNF]
  have eF : br a b (witt p + eta k) + ν • DI + O + Rpr b 0 + st (eta 0) + 0 = dNF a b ν p k O := by
    simp [Rpr_zero, dNF]
  rw [eD, eF] at this
  rw [this]
  have e2 : coefA a b ν p 0 0 B = eta (LcL a (b + 2) ν p B) := by rw [← Lc_eq]; simp [coefA, Lc]
  rw [e2, eta_eq_zero]

/-- Corollary cor:TPdelta(A)(ii): the same for `(W(a,1), ⋆_B)` with `L_2` (via Theorem thm:TPQDer(B)). -/
theorem crit_starB (a : ℂ) (B : ℤ →₀ ℂ) (p k : ℤ →₀ ℂ) (ν : ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a 1 O) :
    (∀ x y, dNF a 1 ν p k O (starB a B x y) = starB a B (dNF a 1 ν p k O x) y + starB a B x (dNF a 1 ν p k O y)) ↔
      LcL a 2 ν p B = 0 := by
  obtain ⟨hO1, hO2⟩ := O_hyps a 1 O hO
  have := TPQDer_B_iff a ν p k 0 0 0 B O 0 0 hO1 hO2 (by simp) (by simp)
  have eD : br a 1 (witt p + eta k) + ν • DI + O + Tvv 1 0 + (1 - 1 : ℂ) • st (eta 0) + 0 = dNF a 1 ν p k O := by
    simp [Tvv_zero, dNF]
  have eF : br a 1 (witt p + eta k) + ν • DI + O + Rpr 1 0 + st (eta 0) + 0 = dNF a 1 ν p k O := by
    simp [Rpr_zero, dNF]
  rw [eD, eF] at this
  rw [this]
  have e2 : coefS a ν p 0 0 B = eta (LcL a 2 ν p B) := by rw [← Lc_eq]; simp [coefS, Lc]
  rw [e2, eta_eq_zero]

/-- Theorem thm:TPLocDer for `(W(a,b), ·_B)`. -/
theorem tpLocDer_dotB (a b : ℂ) (B : ℤ →₀ ℂ) (HD : HDerG a b) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ d, IsDerM a b (dotB B) d ∧ Δ x = d x) : IsDerM a b (dotB B) Δ :=
  tpLocDer_gen a b (b + 2) B (dotB B) HD (crit_dotB a b B) Δ hΔ

/-- Theorem thm:TPLocDer for `(W(a,1), ⋆_B)`. -/
theorem tpLocDer_starB (a : ℂ) (B : ℤ →₀ ℂ) (HD : HDerG a 1) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ d, IsDerM a 1 (starB a B) d ∧ Δ x = d x) : IsDerM a 1 (starB a B) Δ :=
  tpLocDer_gen a 1 2 B (starB a B) HD (crit_starB a B) Δ hΔ

/-! ### The product `∘_w` (`b = 1`, `a = A₀ ∈ ℤ`) -/


lemma epsA_wI (A0 : ℤ) (X Y : ℤ →₀ ℂ) : epsA A0 (witt X + eta Y) = Y (-A0) := by
  simp [epsA, witt_apply_true, eta_apply_true]

lemma epsA_IsO (A0 : ℤ) (O : W →ₗ[ℂ] W) (hO : IsO (A0:ℂ) 1 O) (x : W) : epsA A0 (O x) = 0 := by
  rcases hO with rfl | ⟨A1, ha, hb⟩
  · simp [epsA]
  have : A1 = A0 := Int.cast_injective (α := ℂ) ha.symm
  subst this
  rcases hb with ⟨h, -⟩ | ⟨-, β, rfl⟩ | ⟨h, -⟩
  · norm_num at h
  · rw [LinearMap.smul_apply, decompL x, map_add, Opow_eta, add_zero, epsA_smul]
    simp only [epsA, Opow_coef]; simp
  · norm_num at h

lemma epsA_br1 (A0 : ℤ) (z x : W) : epsA A0 (br (A0:ℂ) 1 z x) = 0 := by
  rw [decompL z, decompL x, br_full, epsA_wI, Finsupp.sub_apply, MB_b1, MB_b1, DL_apply, DL_apply]; simp

lemma epsA_dNF (A0 : ℤ) (ν : ℂ) (p k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO (A0:ℂ) 1 O) (x : W) :
    epsA A0 (dNF (A0:ℂ) 1 ν p k O x) = ν * epsA A0 x := by
  simp only [dNF, LinearMap.add_apply, LinearMap.smul_apply, epsA_add, epsA_smul, epsA_br1, epsA_IsO A0 O hO,
    epsA_DI]; ring

lemma circ_apply' (A0 : ℤ) (w x y : W) : circ A0 w x y = (epsA A0 x * epsA A0 y) • w := rfl

/-- Theorem thm:TPLocDer for `(W(A₀,1), ∘_w)`, `w ≠ 0`. -/
theorem tpLocDer_circ (A0 : ℤ) (HD : HDerG (A0:ℂ) 1) (w : W) (hw : w ≠ 0) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ d, IsDerM (A0:ℂ) 1 (circ A0 w) d ∧ Δ x = d x) : IsDerM (A0:ℂ) 1 (circ A0 w) Δ := by
  have hLie : IsDer (A0:ℂ) 1 Δ := lieLocDerB _ _ HD Δ (fun x => by
    obtain ⟨d, hd, hx⟩ := hΔ x; exact ⟨d, hd.1, hx⟩)
  obtain ⟨p, k, ν, O, hO, hΔf⟩ := HD Δ hLie
  have hΔe := dNF_of _ _ Δ p k ν O hΔf
  refine ⟨hLie, ?_⟩
  have crit := TPdelta_Aiii A0 ν p k O (epsA_IsO A0 O hO) w hw
  rw [hΔe]
  refine crit.2 ?_
  change dNF (A0:ℂ) 1 ν p k O w = (2 * ν) • w
  rw [← hΔe]
  set I0 : W := eta (single (-A0) 1)
  have epsI0 : epsA A0 I0 = 1 := by simp [I0, epsA, eta_apply_true]
  -- the derivation `d_s` at `x_s = w + sI_{-a}`
  have key : ∀ s : ℂ, epsA A0 w + s ≠ 0 → ∃ (q kq : ℤ →₀ ℂ) (Oq : W →ₗ[ℂ] W), IsO (A0:ℂ) 1 Oq ∧
      dNF (A0:ℂ) 1 0 q kq Oq (w + s • I0) = 0 ∧ Δ w - (2 * ν) • w = dNF (A0:ℂ) 1 0 q kq Oq w := by
    intro s hs
    obtain ⟨d, ⟨hdL, hdM⟩, hx⟩ := hΔ (w + s • I0)
    obtain ⟨ps, ks, νs, Os, hOs, hdf⟩ := HD d hdL
    have hde := dNF_of _ _ d ps ks νs Os hdf
    have hdw : d w = (2 * νs) • w := by
      rw [hde]; exact (TPdelta_Aiii A0 νs ps ks Os (epsA_IsO A0 Os hOs) w hw).1 (by rw [hde] at hdM; exact hdM)
    have hν : νs = ν := by
      have e1 := congrArg (epsA A0) hx
      rw [hΔe, hde, epsA_dNF A0 ν p k O hO, epsA_dNF A0 νs ps ks Os hOs, epsA_add, epsA_smul, epsI0, mul_one] at e1
      exact (mul_right_cancel₀ hs e1).symm
    subst hν
    have hdiff : dNF (A0:ℂ) 1 0 (p - ps) (k - ks) (O - Os) = Δ - d := by
      rw [hΔe, hde, dNF_sub, sub_self]
    refine ⟨p - ps, k - ks, O - Os, IsO_sub' _ _ _ _ hO hOs, ?_, ?_⟩
    · rw [hdiff, LinearMap.sub_apply, hx, sub_self]
    · rw [hdiff, LinearMap.sub_apply, hdw]
  have hI0 : ∀ (q kq : ℤ →₀ ℂ) (Oq : W →ₗ[ℂ] W), IsO (A0:ℂ) 1 Oq →
      dNF (A0:ℂ) 1 0 q kq Oq I0 = eta (-MB (A0:ℂ) 1 q (single (-A0) 1)) := by
    intro q kq Oq hOq; rw [dNF_eta _ _ _ q kq Oq hOq, zero_smul, add_zero]
  apply sub_eq_zero.1
  by_cases hPw : wpL w ≠ 0
  · -- `P_w ≠ 0`
    obtain ⟨q, kq, Oq, hOq, hzero, hu⟩ := key (1 - epsA A0 w) (by ring_nf; norm_num)
    have hinI : wpL (Δ w - (2 * ν) • w) = 0 := by
      rw [hu]
      have : dNF (A0:ℂ) 1 0 q kq Oq w = -((1 - epsA A0 w) • dNF (A0:ℂ) 1 0 q kq Oq I0) := by
        rw [map_add, map_smul] at hzero; linear_combination (norm := module) hzero
      rw [this, hI0 q kq Oq hOq]; simp
    obtain ⟨dw, ⟨hdwL, hdwM⟩, hxw⟩ := hΔ w
    obtain ⟨pw, kw, νw, Ow, hOw, hdwf⟩ := HD dw hdwL
    have hdwe := dNF_of _ _ dw pw kw νw Ow hdwf
    have hdw : dw w = (2 * νw) • w := by
      rw [hdwe]; exact (TPdelta_Aiii A0 νw pw kw Ow (epsA_IsO A0 Ow hOw) w hw).1 (by rw [hdwe] at hdwM; exact hdwM)
    rw [hxw, hdw, ← sub_smul, map_smul] at hinI
    have hν : 2 * νw - 2 * ν = 0 := (smul_eq_zero.1 hinI).resolve_right hPw
    rw [hxw, hdw, ← sub_smul, hν, zero_smul]
  · push Not at hPw
    by_cases hε : epsA A0 w ≠ 0
    · obtain ⟨q, kq, Oq, hOq, hzero, hu⟩ := key 0 (by rw [add_zero]; exact hε)
      rw [hu]; rw [zero_smul, add_zero] at hzero; exact hzero
    · push Not at hε
      obtain ⟨q, kq, Oq, hOq, hzero, hu⟩ := key 1 (by rw [hε, zero_add]; exact one_ne_zero)
      have hw' : w = eta (ipL w) := by conv_lhs => rw [decompL w, hPw, map_zero, zero_add]
      set Yw := ipL w + single (-A0) 1
      have hx1 : w + (1:ℂ) • I0 = eta Yw := by rw [one_smul, hw']; simp [Yw, I0, map_add]
      rw [hx1, dNF_eta _ _ _ q kq Oq hOq, zero_smul, add_zero, eta_eq_zero, neg_eq_zero, MB_b1] at hzero
      have hq : q = 0 := by
        by_contra hq0
        apply DL_ker_not_twoPt _ _ hzero
        apply twoPt_lmul q Yw hq0
        have hQw : ipL w ≠ 0 := by intro h; apply hw; rw [hw', h, map_zero]
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hQw
        have hj' : ipL w j ≠ 0 := Finsupp.mem_support_iff.1 hj
        have hjA : j ≠ -A0 := by
          intro h; subst h; apply hj'
          have := epsA_wI A0 (wpL w) (ipL w); rw [← decompL] at this; rw [← this, hε]
        have hYj : Yw j ≠ 0 := by simp only [Yw, Finsupp.add_apply]; rw [single_eq_of_ne hjA, add_zero]; exact hj'
        have hYA : Yw (-A0) ≠ 0 := by
          simp only [Yw, Finsupp.add_apply, single_eq_same]
          have := epsA_wI A0 (wpL w) (ipL w); rw [← decompL, hε] at this; rw [← this]; norm_num
        rcases lt_or_gt_of_ne hjA with h | h
        · exact ⟨j, -A0, h, hYj, hYA⟩
        · exact ⟨-A0, j, h, hYA, hYj⟩
      subst hq
      rw [hu]
      have : dNF (A0:ℂ) 1 0 0 kq Oq w = -((1:ℂ) • dNF (A0:ℂ) 1 0 0 kq Oq I0) := by
        have hz := (key 1 (by rw [hε, zero_add]; exact one_ne_zero))
        rw [one_smul]
        have e0 : dNF (A0:ℂ) 1 0 0 kq Oq (w + (1:ℂ) • I0) = 0 := by
          rw [hx1, dNF_eta _ _ _ 0 kq Oq hOq]; simp
        rw [map_add, map_smul, one_smul] at e0; linear_combination (norm := module) e0
      rw [this, hI0 0 kq Oq hOq]; simp

/-! ### Theorem thm:TPLocAut for `·_B`, `⋆_B` -/

lemma EN_mul (a b : ℂ) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) (h1 : ∀ Q y, mul (eta Q) y = 0)
    (h2 : ∀ x Q, mul x (eta Q) = 0) (h3 : ∀ x y, wpL (mul x y) = 0)
    (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (x y : W) :
    EN a b k O (mul x y) = mul (EN a b k O x) (EN a b k O y) := by
  obtain ⟨hI, hw, -⟩ := N_props a b k O hO
  have hN : ∀ z, (br a b (eta k) + O) z = eta (ipL ((br a b (eta k) + O) z)) := by
    intro z; conv_lhs => rw [decompL ((br a b (eta k) + O) z)]
    rw [hw, map_zero, zero_add]
  have hm : mul x y = eta (ipL (mul x y)) := by
    conv_lhs => rw [decompL (mul x y)]
    rw [h3, map_zero, zero_add]
  have hz : (br a b (eta k) + O) (mul x y) = 0 := by rw [hm, hI]
  have hb : ∀ u v, mul (x + eta u) (y + eta v) = mul x y := by
    intro u v; rw [LinearMap.map_add₂, h1, add_zero, map_add (mul x), h2, add_zero]
  rw [EN_app, EN_app, EN_app, hz, add_zero, hN x, hN y, hb]

/-- Theorem thm:TPLocAut for products that vanish on `I` and take values in `I` (`·_B`, `⋆_B`). -/
theorem tpLocAut_gen (a b : ℂ) (HAut : HAutG a b) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (h1 : ∀ Q y, mul (eta Q) y = 0) (h2 : ∀ x Q, mul x (eta Q) = 0) (h3 : ∀ x y, wpL (mul x y) = 0)
    (Δ : W →ₗ[ℂ] W) (hΔ : ∀ x, ∃ g, IsAutM a b mul g ∧ Δ x = g x) : IsAutM a b mul Δ := by
  have hW : IsAutB a b Δ := lieLocAutB a b HAut Δ (fun x => by
    obtain ⟨g, hg, hx⟩ := hΔ x; exact ⟨g, hg.1, hx⟩)
  refine ⟨hW, ?_⟩
  obtain ⟨Q, hQ⟩ := exists_test a b 0
  obtain ⟨fx, ⟨hfx, hfxm⟩, hx⟩ := hΔ (witt (Pe 0) + eta Q)
  obtain ⟨gi, hgi, hgf, hfg⟩ := isAutB_inv a b fx hfx
  obtain ⟨k, O, hO, hg, -⟩ := ann_B a b HAut 0 Q hQ (gi ∘ₗ Δ) (isAutB_comp a b _ _ hgi hW)
    (by rw [LinearMap.comp_apply, hx, hgf])
  have hΔeq : ∀ y, Δ y = fx (EN a b k O y) := fun y => by rw [← hg, LinearMap.comp_apply, hfg]
  intro x y
  rw [hΔeq, hΔeq, hΔeq, EN_mul a b mul h1 h2 h3 k O hO, hfxm]

lemma dotB_app (B : ℤ →₀ ℂ) (x y : W) : dotB B x y = st (eta B) (st x y) := rfl
lemma starB_app (a : ℂ) (B : ℤ →₀ ℂ) (x y : W) : starB a B x y = Da a (st (eta B) (st x y)) := rfl

lemma st_etaB_I (B Q : ℤ →₀ ℂ) (y : W) : st (eta B) (st (eta Q) y) = 0 := by
  have := dotB_I_left B (eta Q) y; rwa [DI_eta] at this

/-- Theorem thm:TPLocAut for `(W(a,b), ·_B)`. -/
theorem tpLocAut_dotB (a b : ℂ) (B : ℤ →₀ ℂ) (HAut : HAutG a b) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ g, IsAutM a b (dotB B) g ∧ Δ x = g x) : IsAutM a b (dotB B) Δ :=
  tpLocAut_gen a b HAut (dotB B) (fun Q y => by rw [dotB_app, st_etaB_I])
    (fun x Q => by rw [dotB_app, st_comm x, st_etaB_I])
    (fun x y => by rw [dotB_app]; exact wpL_of_I _ (dotB_in_I B x y)) Δ hΔ

/-- Theorem thm:TPLocAut for `(W(a,1), ⋆_B)`. -/
theorem tpLocAut_starB (a : ℂ) (B : ℤ →₀ ℂ) (HAut : HAutG a 1) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ g, IsAutM a 1 (starB a B) g ∧ Δ x = g x) : IsAutM a 1 (starB a B) Δ :=
  tpLocAut_gen a 1 HAut (starB a B) (fun Q y => by rw [starB_app, st_etaB_I, map_zero])
    (fun x Q => by rw [starB_app, st_comm x, st_etaB_I, map_zero])
    (fun x y => by rw [starB_app]; exact wpL_of_I _ (DI_Da a _)) Δ hΔ

/-! ### Theorem thm:TPLocAut for `∘_w` -/

lemma sig_epsA (A0 ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hs : s + A0 = ε * A0) (x : W) :
    epsA A0 (sig ε s γ μ x) = μ * γ ^ (-A0) * epsA A0 x := by
  unfold epsA
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single i c =>
    obtain ⟨_|_, n⟩ := i
    · simp [sig, sigB, single_apply]
    · simp only [sig, linearCombination_single, sigB, Finsupp.smul_apply, single_apply, smul_eq_mul, Prod.mk.injEq,
        true_and]
      by_cases hn : n = -A0
      · subst hn
        rw [if_pos (by rcases hε with rfl | rfl <;> omega), if_pos rfl]; ring
      · rw [if_neg (by rcases hε with rfl | rfl <;> omega), if_neg hn]; ring

lemma sig_I0 (A0 ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hs : s + A0 = ε * A0) :
    sig ε s γ μ (eta (single (-A0) 1)) = (μ * γ ^ (-A0)) • eta (single (-A0) 1) := by
  have he : eta (single (-A0) (1:ℂ)) = single (true, -A0) 1 := by simp [eta]
  rw [he]; simp only [sig, linearCombination_single, sigB, one_smul]
  rw [show ε * -A0 + s = -A0 by rcases hε with rfl | rfl <;> omega, smul_single, smul_eq_mul, mul_one]

/-- every automorphism of `W(A₀,1)` rescales `ε_a` and `I_{-a}` by the same scalar `κ_f`. -/
lemma eps_aut (A0 : ℤ) (HAut : HAutG (A0:ℂ) 1) (g : W →ₗ[ℂ] W) (hg : IsAutB (A0:ℂ) 1 g) :
    ∃ κ : ℂ, (∀ x, epsA A0 (g x) = κ * epsA A0 x) ∧ g (eta (single (-A0) 1)) = κ • eta (single (-A0) 1) := by
  obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, rfl⟩ := HAut g hg
  have hs' : s + A0 = ε * A0 := by exact_mod_cast hs
  refine ⟨μ * γ ^ (-A0), fun x => ?_, ?_⟩
  · rw [LinearMap.comp_apply, EN_app, epsA_add, LinearMap.add_apply, epsA_add, epsA_br1, epsA_IsO A0 O hO,
      add_zero, add_zero, sig_epsA A0 ε s γ μ hε hs']
  · rw [LinearMap.comp_apply, sig_I0 A0 ε s γ μ hε hs', map_smul, EN_eta _ _ k O hO]

/-- Theorem thm:TPLocAut for `(W(A₀,1), ∘_w)`, `w ≠ 0`. -/
theorem tpLocAut_circ (A0 : ℤ) (HAut : HAutG (A0:ℂ) 1) (w : W) (hw : w ≠ 0) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ g, IsAutM (A0:ℂ) 1 (circ A0 w) g ∧ Δ x = g x) : IsAutM (A0:ℂ) 1 (circ A0 w) Δ := by
  have hW : IsAutB (A0:ℂ) 1 Δ := lieLocAutB _ _ HAut Δ (fun x => by
    obtain ⟨g, hg, hx⟩ := hΔ x; exact ⟨g, hg.1, hx⟩)
  refine ⟨hW, ?_⟩
  set I0 : W := eta (single (-A0) 1)
  have epsI0 : epsA A0 I0 = 1 := by simp [I0, epsA, eta_apply_true]
  set s : ℂ := 1 - epsA A0 w
  set xs := w + s • I0
  have hxs : epsA A0 xs = 1 := by simp only [xs, s, epsA_add, epsA_smul, epsI0]; ring
  obtain ⟨fs, ⟨hfs, hfsm⟩, hx⟩ := hΔ xs
  obtain ⟨gi, hgi, hgf, hfg⟩ := isAutB_inv _ _ fs hfs
  set g := gi ∘ₗ Δ
  have hgx : g xs = xs := by simp only [g, LinearMap.comp_apply, hx, hgf]
  obtain ⟨κg, hκg, hgI⟩ := eps_aut A0 HAut g (isAutB_comp _ _ _ _ hgi hW)
  have hκ1 : κg = 1 := by have := hκg xs; rw [hgx, hxs, mul_one] at this; exact this.symm
  have hgw : g w = w := by
    have : w = xs - s • I0 := by simp [xs]
    rw [this, map_sub, map_smul, hgx, hgI, hκ1, one_smul]
  set epsL : W →ₗ[ℂ] ℂ := Finsupp.lapply (true, -A0)
  have hepsL : ∀ x, epsL x = epsA A0 x := fun x => rfl
  obtain ⟨κ, hκ, hfw⟩ := (circ_qaut_iff epsL ⟨I0, by rw [hepsL, epsI0]; exact one_ne_zero⟩ w hw fs fs).1
    (fun x y => by have := hfsm x y; simp only [circ_apply'] at this; simpa only [hepsL] using this)
  have hΔeq : ∀ y, Δ y = fs (g y) := fun y => by simp only [g, LinearMap.comp_apply, hfg]
  have hΔε : ∀ x, epsA A0 (Δ x) = κ * epsA A0 x := fun x => by
    rw [hΔeq, ← hepsL, hκ, hepsL, hκg, hκ1, one_mul]
  have hΔw : Δ w = κ ^ 2 • w := by rw [hΔeq, hgw, hfw]
  intro x y
  rw [circ_apply', circ_apply', map_smul, hΔw, hΔε, hΔε, smul_smul]; ring_nf

end Wab
