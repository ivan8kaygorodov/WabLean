/-
  PART 9, §3: Theorem thm:classcirc — the structures `∘_w` on `W(0,1)` (`a = 0` by Lemma lem:basic (A)).
  (A) `∘_w ≅ ∘_{w'}` iff `f(w) = μ²w'` for an automorphism `f = (id+N)σ_{ε,0,γ,μ}`; in coordinates
  `w = P + Qη`: `P' = μ^{-2}εφ(P)`, `Q' = μ^{-2}(μφ(Q) + D_0(kεφ(P)) + cD_0²(εφ(P)))`.
  (B) normal forms (i)–(iv). Uniqueness statements use `HAutG 0 1` (Corollary cor:LieAut).
-/
import WabLean.P9ExIII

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

/-! ### The automorphisms of `W(0,1)` in coordinates -/

/-- in `W(a,1)`: `[kη, P] = D_a(Pk)η`. -/
lemma MB_one (a : ℂ) (P k : ℤ →₀ ℂ) : MB a 1 P k = DL a (lmul P k) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [lmul_zero_left]
  | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, lmul_add_left, map_add]
  | single n x =>
    induction k using Finsupp.induction_linear with
    | zero => simp [lmul_zero_right]
    | add f g hf hg => rw [map_add, hf, hg, lmul_add_right, map_add]
    | single j y =>
      rw [show single n x = x • single n (1:ℂ) by simp, show single j y = y • single j (1:ℂ) by simp]
      simp only [map_smul, LinearMap.smul_apply, MB_single_single, lmul_smul_left, lmul_smul_right,
        lmul_single_single, DL_single]
      ext N; simp only [Finsupp.smul_apply, single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring

lemma Opow02_witt (P : ℤ →₀ ℂ) : Opow 0 2 (witt P) = eta (DL 0 (DL 0 P)) := by
  ext ⟨t, N⟩; rcases t with _ | _
  · rw [eta_apply_false, ← wpL_apply, Opow_witt_I]; rfl
  · rw [eta_apply_true, Opow_coef, DL_apply, DL_apply]; simp; ring

lemma isO01_iff (O : W →ₗ[ℂ] W) (hO : IsO 0 1 O) : ∃ c : ℂ, O = c • Opow 0 2 := by
  rcases hO with rfl | ⟨A0, hA0, h⟩
  · exact ⟨0, by simp⟩
  · have : A0 = 0 := by exact_mod_cast hA0.symm
    subst this
    rcases h with ⟨h1, -⟩ | ⟨-, β, hβ⟩ | ⟨h1, -⟩
    · norm_num at h1
    · exact ⟨β, hβ⟩
    · norm_num at h1

lemma isO01_smul (c : ℂ) : IsO 0 1 (c • Opow 0 2) :=
  Or.inr ⟨0, by simp, Or.inr (Or.inl ⟨rfl, c, rfl⟩)⟩

/-- `f(P + Qη)` for `f = (id + ad(kη) + cO₃)σ_{ε,0,γ,μ}` on `W(0,1)`. -/
lemma circ_f (k : ℤ →₀ ℂ) (c : ℂ) (ε : ℤ) (γ μ : ℂ) (P Q : ℤ →₀ ℂ) :
    (EN 0 1 k (c • Opow 0 2) ∘ₗ sig ε 0 γ μ) (witt P + eta Q) =
      witt ((ε:ℂ) • phiE ε γ P) + eta (μ • phiE ε γ Q + DL 0 (lmul ((ε:ℂ) • phiE ε γ P) k) +
        c • DL 0 (DL 0 ((ε:ℂ) • phiE ε γ P))) := by
  rw [LinearMap.comp_apply, map_add, sig_witt, sig_eta, shiftL_zero, map_add,
    EN_witt 0 1 k _ (isO01_smul c), EN_eta 0 1 k _ (isO01_smul c), MB_one, LinearMap.smul_apply,
    Opow02_witt, ← map_smul eta, ipL_eta]
  simp only [map_add, map_smul]; abel

lemma epsA0_eta (Q : ℤ →₀ ℂ) : epsA 0 (eta Q) = Q 0 := by simp [epsA, eta_apply_true]
lemma epsA0_witt (P : ℤ →₀ ℂ) : epsA 0 (witt P) = 0 := by simp [epsA, witt_apply_true]

/-- `ε_0 ∘ f = μ ε_0` for `f = (id+N)σ_{ε,0,γ,μ}`. -/
lemma eps_circ_f (k : ℤ →₀ ℂ) (c : ℂ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (γ μ : ℂ) (x : W) :
    epsA 0 ((EN 0 1 k (c • Opow 0 2) ∘ₗ sig ε 0 γ μ) x) = μ * epsA 0 x := by
  have hx : epsA 0 x = ipL x 0 := by simp [epsA, ipL_apply]
  conv_lhs => rw [decompL x]
  rw [circ_f, hx]
  simp only [map_add, epsA_add, epsA0_witt, epsA0_eta, zero_add, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, DL_apply]
  have := phiE_apply_mul ε hε γ (ipL x) 0
  rw [mul_zero] at this; rw [this]; simp

/-! ### Theorem thm:classcirc (A) -/

/-- the action of Theorem thm:classcirc (A) on `w = P + Qη`. -/
def CAct (P Q P' Q' : ℤ →₀ ℂ) : Prop :=
  ∃ (ε : ℤ) (γ μ c : ℂ) (k : ℤ →₀ ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧
    P' = (μ ^ 2)⁻¹ • ((ε:ℂ) • phiE ε γ P) ∧
    Q' = (μ ^ 2)⁻¹ • (μ • phiE ε γ Q + DL 0 (lmul ((ε:ℂ) • phiE ε γ P) k) +
      c • DL 0 (DL 0 ((ε:ℂ) • phiE ε γ P)))

lemma iso_circ_of (P Q P' Q' : ℤ →₀ ℂ) (h : CAct P Q P' Q') :
    IsoP 0 1 (circ 0 (witt P + eta Q)) (circ 0 (witt P' + eta Q')) := by
  obtain ⟨ε, γ, μ, c, k, hε, hγ, hμ, hP, hQ⟩ := h
  set f := EN 0 1 k (c • Opow 0 2) ∘ₗ sig ε 0 γ μ
  have hf : IsAutB 0 1 f := isAutB_comp 0 1 _ _ (isAutB_EN 0 1 k _ (isO01_smul c))
    (isAutB_sig 0 1 ε 0 γ μ hε hγ hμ (by simp))
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  have hw : f (witt P + eta Q) = (μ ^ 2) • (witt P' + eta Q') := by
    rw [circ_f, hP, hQ, smul_add, ← map_smul witt, ← map_smul eta, smul_inv_smul₀ hμ2, smul_inv_smul₀ hμ2]
  refine ⟨f, hf, fun x y => ?_⟩
  rw [circ_apply, circ_apply, map_smul, hw, eps_circ_f k c ε hε, eps_circ_f k c ε hε, smul_smul]
  congr 1; ring

/-- Theorem thm:classcirc (A): `(W(0,1),∘_w) ≅ (W(0,1),∘_{w'})` iff `f(w) = μ²w'` for an automorphism
`f = (id+N)σ_{ε,0,γ,μ}`, i.e. iff `P' = μ^{-2}εφ(P)` and `Q' = μ^{-2}(μφ(Q) + D_0(kεφ(P)) + cD_0²(εφ(P)))`. -/
theorem classcirc_A (HAut : HAutG 0 1) (P Q P' Q' : ℤ →₀ ℂ) :
    IsoP 0 1 (circ 0 (witt P + eta Q)) (circ 0 (witt P' + eta Q')) ↔ CAct P Q P' Q' := by
  refine ⟨fun ⟨g, hg, hgm⟩ => ?_, iso_circ_of P Q P' Q'⟩
  obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hge⟩ := HAut g hg
  have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by simpa using hs)
  subst hs0
  obtain ⟨c, rfl⟩ := isO01_iff O hO
  have hI : epsA 0 (eta (single 0 1)) = 1 := by rw [epsA0_eta]; simp
  have h1 := hgm (eta (single 0 1)) (eta (single 0 1))
  rw [circ_apply, circ_apply, hI, hge, eps_circ_f k c ε hε, hI, one_mul, one_smul, mul_one, circ_f] at h1
  have h2 : witt ((ε:ℂ) • phiE ε γ P) + eta (μ • phiE ε γ Q + DL 0 (lmul ((ε:ℂ) • phiE ε γ P) k) +
      c • DL 0 (DL 0 ((ε:ℂ) • phiE ε γ P))) = witt ((μ ^ 2) • P') + eta ((μ ^ 2) • Q') := by
    rw [h1, smul_add, map_smul, map_smul, sq]
  obtain ⟨e1, e2⟩ := witt_eta_inj h2
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  refine ⟨ε, γ, μ, c, k, hε, hγ, hμ, ?_, ?_⟩
  · rw [e1, smul_smul, inv_mul_cancel₀ hμ2, one_smul]
  · rw [e2, smul_smul, inv_mul_cancel₀ hμ2, one_smul]

/-! ### Invariants and reductions -/

lemma cact_Q0_param (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (γ μ c : ℂ) (hμ : μ ≠ 0) (k P Q : ℤ →₀ ℂ) :
    ((μ ^ 2)⁻¹ • (μ • phiE ε γ Q + DL 0 (lmul ((ε:ℂ) • phiE ε γ P) k) +
      c • DL 0 (DL 0 ((ε:ℂ) • phiE ε γ P)))) 0 = μ⁻¹ * Q 0 := by
  simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, DL_apply]
  have := phiE_apply_mul ε hε γ Q 0
  rw [mul_zero] at this
  rw [this]; simp only [Int.cast_zero, add_zero, zero_mul, mul_zero, zpow_zero, one_mul]
  field_simp

/-- `Q'_0 = μ^{-1}Q_0`: in particular, `Q_0 = 0` is invariant. -/
lemma cact_Q0 (P Q P' Q' : ℤ →₀ ℂ) (h : CAct P Q P' Q') : ∃ μ : ℂ, μ ≠ 0 ∧ Q' 0 = μ⁻¹ * Q 0 := by
  obtain ⟨ε, γ, μ, c, k, hε, hγ, hμ, -, rfl⟩ := h
  exact ⟨μ, hμ, cact_Q0_param ε hε γ μ c hμ k P Q⟩

lemma cact_bact (P Q P' Q' : ℤ →₀ ℂ) (h : CAct P Q P' Q') : BAct 0 P P' := by
  obtain ⟨ε, γ, μ, c, k, hε, hγ, hμ, rfl, -⟩ := h
  refine (BAct_iff 0 P _).2 ⟨ε, 0, γ, (μ ^ 2)⁻¹ * ε, hε, hγ,
    mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hμ)) (by rcases hε with rfl | rfl <;> norm_num), by simp, ?_⟩
  rw [shiftL_zero, smul_smul]

lemma bact_cact (P P' : ℤ →₀ ℂ) (h : BAct 0 P P') (Q : ℤ →₀ ℂ) : ∃ Q', CAct P Q P' Q' := by
  obtain ⟨ε, s, γ, μ', hε, hγ, hμ', hs, rfl⟩ := (BAct_iff 0 P P').1 h
  have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by simpa using hs)
  subst hs0
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨μ, hμsq⟩ := IsAlgClosed.exists_pow_nat_eq ((ε:ℂ) / μ') (show 0 < 2 by norm_num)
  have hμ : μ ≠ 0 := by rintro rfl; rw [zero_pow (by norm_num)] at hμsq; exact div_ne_zero hεne hμ' hμsq.symm
  refine ⟨_, ε, γ, μ, 0, 0, hε, hγ, hμ, ?_, rfl⟩
  rw [shiftL_zero, smul_smul, hμsq]; congr 1
  have hεε : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  field_simp
  first | done | linear_combination μ' * hεε | (rcases hε with rfl | rfl <;> norm_num)

/-- `P = 0` is an isomorphism invariant. -/
lemma cact_P0 (P Q P' Q' : ℤ →₀ ℂ) (h : CAct P Q P' Q') : (P = 0 ↔ P' = 0) := by
  constructor
  · rintro rfl; exact bact_zero 0 P' (cact_bact 0 Q P' Q' h)
  · intro h0; by_contra hP
    exact (bact_wid 0 P P' hP (cact_bact P Q P' Q' h)).1 h0

/-! ### (i): `P = 0` -/

/-- Theorem thm:classcirc (B)(i): `∘_{Qη} ≅ ∘_{Q'η}` iff `Q' = μt^sQ(γt^ε)` (eq:B-act with `a = 0`);
hence the normal forms of `Q` are those of Theorem thm:normalB for `a = 0`. -/
theorem classcirc_i (HAut : HAutG 0 1) (Q Q' : ℤ →₀ ℂ) :
    IsoP 0 1 (circ 0 (eta Q)) (circ 0 (eta Q')) ↔ BAct 0 Q Q' := by
  have e : ∀ X : ℤ →₀ ℂ, eta X = witt 0 + eta X := fun X => by simp
  rw [e Q, e Q', classcirc_A HAut]
  constructor
  · rintro ⟨ε, γ, μ, c, k, hε, hγ, hμ, -, rfl⟩
    refine (BAct_iff 0 Q _).2 ⟨ε, 0, γ, μ⁻¹, hε, hγ, inv_ne_zero hμ, by simp, ?_⟩
    simp only [shiftL_zero, LinearMap.map_zero, smul_zero, lmul_zero_left, add_zero, smul_smul]
    congr 1; field_simp
  · intro h
    obtain ⟨ε, s, γ, μ', hε, hγ, hμ', hs, rfl⟩ := (BAct_iff 0 Q Q').1 h
    have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by simpa using hs)
    subst hs0
    refine ⟨ε, γ, μ'⁻¹, 0, 0, hε, hγ, inv_ne_zero hμ', by simp, ?_⟩
    simp only [shiftL_zero, LinearMap.map_zero, smul_zero, lmul_zero_left, add_zero, smul_smul]
    congr 1; field_simp

/-! ### (ii), (iii): monomial `P` -/

lemma lmul_neg_r (R X : ℤ →₀ ℂ) : lmul R (-X) = -lmul R X := by
  rw [lmul_comm, lmul_neg_left, lmul_comm]

/-- the `Q` with `Q_0 = 0` can be removed when `P` is a monomial. -/
lemma cact_mono_kill (m : ℤ) (c : ℂ) (hc : c ≠ 0) (Q : ℤ →₀ ℂ) :
    CAct (single m c) Q (single m c) (single 0 (Q 0)) := by
  obtain ⟨Y, hY⟩ := DL_surj 0 (Q - single 0 (Q 0)) (fun N hN => by
    have : N = 0 := by exact_mod_cast (show (N:ℂ) = 0 by simpa using hN)
    subst this; simp)
  refine ⟨1, 1, 1, 0, -lmul (single (-m) c⁻¹) Y, Or.inl rfl, one_ne_zero, one_ne_zero, ?_, ?_⟩
  · simp [phiE_one]
  · simp only [Int.cast_one, one_smul, phiE_one, lmul_neg_r, one_pow, inv_one, zero_smul, add_zero, map_neg]
    rw [lmul_div m c hc, hY]; abel

/-- `L_m + Qη` with `m ≥ 1`: reduction to `L_m` or `L_m + I_0`. -/
theorem classcirc_ii_exists (m : ℤ) (hm : 1 ≤ m) (Q : ℤ →₀ ℂ) :
    IsoP 0 1 (circ 0 (witt (single m 1) + eta Q)) (circ 0 (witt (single m 1))) ∨
    IsoP 0 1 (circ 0 (witt (single m 1) + eta Q)) (circ 0 (witt (single m 1) + eta (single 0 1))) := by
  have h1 := iso_circ_of _ _ _ _ (cact_mono_kill m 1 one_ne_zero Q)
  by_cases hq : Q 0 = 0
  · left; rw [hq, single_zero, map_zero, add_zero] at h1; exact h1
  · right
    refine isoP_trans h1 (iso_circ_of _ _ _ _ ?_)
    obtain ⟨γ, hγ, hγm⟩ := exists_zpow_eq m hm (Q 0 ^ 2) (pow_ne_zero 2 hq)
    refine ⟨1, γ, Q 0, 0, 0, Or.inl rfl, hγ, hq, ?_, ?_⟩
    · rw [phiE_single, Int.cast_one, one_smul, smul_single, one_mul, hγm, smul_eq_mul, one_mul,
        inv_mul_cancel₀ (pow_ne_zero 2 hq)]
    · rw [phiE_single, lmul_zero_right, LinearMap.map_zero, add_zero, zero_smul, add_zero, smul_single,
        smul_single]
      simp only [mul_zero, zpow_zero, mul_one, smul_eq_mul]; congr 1; field_simp

/-- every monomial `P = ct^m` with `m ≠ 0` can be brought to `t^{|m|}`. -/
theorem classcirc_mono_norm (m : ℤ) (hm : m ≠ 0) (c : ℂ) (hc : c ≠ 0) (Q : ℤ →₀ ℂ) :
    ∃ Q', IsoP 0 1 (circ 0 (witt (single m c) + eta Q)) (circ 0 (witt (single |m| 1) + eta Q')) := by
  have hb : BAct 0 (single m c) (single |m| 1) := by
    obtain ⟨γ, hγ, hγm⟩ := exists_zpow_eq' m hm c⁻¹ (inv_ne_zero hc)
    rcases le_or_gt 0 m with h | h
    · rw [abs_of_nonneg h]
      exact bact_of_plus 0 _ _ γ 1 hγ one_ne_zero (fun N => by
        simp only [single_apply, one_mul]; split_ifs with e <;> subst_vars <;> simp [hγm, hc])
    · rw [abs_of_neg h]
      refine bact_of_minus 0 _ _ 0 (by simp) γ 1 hγ one_ne_zero (fun N => ?_)
      simp only [single_apply, one_mul]
      by_cases e : N = -m
      · subst e
        rw [if_pos rfl, if_pos (by ring), show (0:ℤ) - -m = m by ring, hγm, inv_mul_cancel₀ hc]
      · rw [if_neg (fun h => e h.symm), if_neg (by omega), mul_zero]
  obtain ⟨Q', hQ'⟩ := bact_cact _ _ hb Q
  exact ⟨Q', iso_circ_of _ _ _ _ hQ'⟩

/-- `|deg P|` of a monomial `P` is an invariant: `ct^m ~ c't^{m'}` forces `m' = ±m`. -/
lemma cact_mono_deg (m m' : ℤ) (c c' : ℂ) (hc' : c' ≠ 0) (Q Q' : ℤ →₀ ℂ)
    (h : CAct (single m c) Q (single m' c') Q') : m' = m ∨ m' = -m := by
  obtain ⟨ε, γ, μ, c0, k, hε, hγ, hμ, hP, -⟩ := h
  rw [phiE_single, smul_single, smul_single, Finsupp.single_eq_single_iff] at hP
  rcases hP with ⟨h1, -⟩ | ⟨h1, -⟩
  · rcases hε with rfl | rfl
    · left; rw [h1, one_mul]
    · right; rw [h1]; ring
  · exact absurd h1 hc'

/-- Theorem thm:classcirc (B)(ii): `L_m` and `L_m + I_0` (`m ≥ 1`) are not isomorphic, and different
`m ≥ 1` give non-isomorphic algebras. -/
theorem classcirc_ii_unique (HAut : HAutG 0 1) (m m' : ℤ) (hm : 1 ≤ m) (hm' : 1 ≤ m') (q q' : ℂ)
    (hq : q = 0 ∨ q = 1) (hq' : q' = 0 ∨ q' = 1) :
    IsoP 0 1 (circ 0 (witt (single m 1) + eta (single 0 q))) (circ 0 (witt (single m' 1) + eta (single 0 q'))) ↔
      m' = m ∧ q' = q := by
  rw [classcirc_A HAut]
  constructor
  · intro h
    obtain ⟨μ, hμ, h0⟩ := cact_Q0 _ _ _ _ h
    have hdeg := cact_mono_deg m m' 1 1 one_ne_zero _ _ h
    refine ⟨by omega, ?_⟩
    rw [single_eq_same, single_eq_same] at h0
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · rfl
    · simp at h0
    · exfalso; rw [mul_one] at h0; exact inv_ne_zero hμ h0.symm
    · rfl
  · rintro ⟨rfl, rfl⟩
    refine ⟨1, 1, 1, 0, 0, Or.inl rfl, one_ne_zero, one_ne_zero, by simp [phiE_one], ?_⟩
    simp [phiE_one, lmul_zero_right]

/-- Theorem thm:classcirc (B)(iii), existence: `P = c` constant gives some `L_0 + qI_0`. -/
theorem classcirc_iii_exists (c : ℂ) (hc : c ≠ 0) (Q : ℤ →₀ ℂ) :
    ∃ q, IsoP 0 1 (circ 0 (witt (single 0 c) + eta Q)) (circ 0 (witt (single 0 1) + eta (single 0 q))) := by
  have h1 := iso_circ_of _ _ _ _ (cact_mono_kill 0 c hc Q)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by norm_num)
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow (by norm_num)] at hμ; exact hc hμ.symm
  refine ⟨μ⁻¹ * Q 0, isoP_trans h1 (iso_circ_of _ _ _ _ ⟨1, 1, μ, 0, 0, Or.inl rfl, one_ne_zero, hμ0, ?_, ?_⟩)⟩
  · rw [phiE_one, Int.cast_one, one_smul, smul_single, hμ, smul_eq_mul, inv_mul_cancel₀ hc]
  · rw [phiE_one, phiE_one, lmul_zero_right, LinearMap.map_zero, add_zero, zero_smul, add_zero, smul_single,
      smul_single, smul_eq_mul, smul_eq_mul]
    congr 1; field_simp

/-- Theorem thm:classcirc (B)(iii): `∘_{L_0+qI_0} ≅ ∘_{L_0+q'I_0}` iff `q' ∈ U_4 q`. -/
theorem classcirc_iii_iff (HAut : HAutG 0 1) (q q' : ℂ) :
    IsoP 0 1 (circ 0 (witt (single 0 1) + eta (single 0 q))) (circ 0 (witt (single 0 1) + eta (single 0 q'))) ↔
      ∃ ζ : ℂ, ζ ^ 4 = 1 ∧ q' = ζ * q := by
  rw [classcirc_A HAut]
  constructor
  · intro h
    obtain ⟨ε, γ, μ, c, k, hε, hγ, hμ, hP, hQ⟩ := h
    have h0 := DFunLike.congr_fun hP 0
    rw [phiE_single, mul_zero, smul_single, smul_single, single_eq_same, single_eq_same, smul_eq_mul,
      smul_eq_mul, zpow_zero, mul_one] at h0
    have hq0 : q' = μ⁻¹ * q := by
      have := DFunLike.congr_fun hQ 0
      rw [cact_Q0_param ε hε γ μ c hμ k _ _, single_eq_same, single_eq_same] at this
      exact this
    refine ⟨μ⁻¹, ?_, hq0⟩
    have hμ2 : μ ^ 2 = ε := by
      have hm : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
      field_simp at h0
      first | linear_combination h0 | linear_combination -h0
    rw [inv_pow, show (4:ℕ) = 2 * 2 by rfl, pow_mul, hμ2]
    rcases hε with rfl | rfl <;> norm_num
  · rintro ⟨ζ, hζ, rfl⟩
    have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
    have hsq : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hζ
    obtain ⟨ε, hε, hεζ⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ζ⁻¹) ^ 2 = ε := by
      rcases mul_eq_zero.1 hsq with h | h
      · exact ⟨1, Or.inl rfl, by rw [inv_pow, show ζ ^ 2 = 1 by linear_combination h]; simp⟩
      · exact ⟨-1, Or.inr rfl, by rw [inv_pow, show ζ ^ 2 = -1 by linear_combination h]; simp⟩
    refine ⟨ε, 1, ζ⁻¹, 0, 0, hε, one_ne_zero, inv_ne_zero hζ0, ?_, ?_⟩
    · rw [phiE_single, smul_single, smul_single, hεζ, mul_zero, zpow_zero, mul_one, smul_eq_mul, smul_eq_mul,
        mul_one, inv_mul_cancel₀ (by rcases hε with rfl | rfl <;> norm_num)]
    · rw [phiE_single, phiE_single, lmul_zero_right, LinearMap.map_zero, add_zero, zero_smul, add_zero, smul_single,
        smul_single]
      simp only [mul_zero, zpow_zero, mul_one, smul_eq_mul]
      congr 1
      first | (field_simp; done) | (field_simp; ring)

/-! ### (iv): `wid(P) = d ≥ 1` -/

/-- Theorem thm:classcirc (B)(iv), existence: `Q` can be replaced by `π_J(Q)` (projection along `D_0(Pℂ[t^{±1}])`). -/
theorem classcirc_iv_exists (P : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hP : HasWin P m0 d) (hd : 1 ≤ d)
    (hJ : Admissible 0 j0 d) (Q : ℤ →₀ ℂ) :
    IsoP 0 1 (circ 0 (witt P + eta Q)) (circ 0 (witt P + eta (piJ 0 P j0 d Q))) := by
  obtain ⟨-, k, hk⟩ := piJ_spec 0 P m0 d j0 hP hd hJ Q
  refine iso_circ_of _ _ _ _ ⟨1, 1, 1, 0, -k, Or.inl rfl, one_ne_zero, one_ne_zero, by simp [phiE_one], ?_⟩
  rw [hk]
  simp only [Int.cast_one, one_smul, phiE_one, lmul_neg_r, one_pow, inv_one, zero_smul, add_zero, map_neg,
    lmul_comm k P]
  abel

/-- Theorem thm:classcirc (B)(iv): for `Q, Q' ∈ ℂ[t^{±1}]_J`, `∘_{P+Qη} ≅ ∘_{P+Q'η}` iff
`Q' = π_J(μ^{-1}φ_{ε,γ}(Q)) + c π_J(D_0²P)` for some `(ε,γ,μ) ∈ G_P` (i.e. `εμ^{-2}φ_{ε,γ}(P) = P`) and `c ∈ ℂ`. -/
theorem classcirc_iv_iff (HAut : HAutG 0 1) (P : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hP : HasWin P m0 d) (hd : 1 ≤ d)
    (hJ : Admissible 0 j0 d) (Q Q' : ℤ →₀ ℂ) (hQ : InJ j0 d Q) (hQ' : InJ j0 d Q') :
    IsoP 0 1 (circ 0 (witt P + eta Q)) (circ 0 (witt P + eta Q')) ↔
      ∃ (ε : ℤ) (γ μ c : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (μ ^ 2)⁻¹ • ((ε:ℂ) • phiE ε γ P) = P ∧
        Q' = piJ 0 P j0 d (μ⁻¹ • phiE ε γ Q) + c • piJ 0 P j0 d (DL 0 (DL 0 P)) := by
  rw [classcirc_A HAut]
  have lin := piJ_add 0 P m0 d j0 hP hd hJ
  have lsm := piJ_smul 0 P m0 d j0 hP hd hJ
  constructor
  · rintro ⟨ε, γ, μ, c, k, hε, hγ, hμ, hPP, hQQ⟩
    have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
    have hεP : (ε:ℂ) • phiE ε γ P = μ ^ 2 • P := by
      conv_rhs => rw [hPP]
      rw [smul_smul, mul_inv_cancel₀ hμ2, one_smul]
    refine ⟨ε, γ, μ, c, hε, hγ, hμ, hPP.symm, ?_⟩
    rw [← lsm, ← lin]
    symm
    refine piJ_unique 0 P m0 d j0 hP hd hJ _ Q' (-k) hQ' ?_
    rw [hQQ, hεP]
    simp only [lmul_smul_left, lmul_neg_left, map_smul, map_neg, lmul_comm k P]
    ext N
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.neg_apply]
    field_simp
    ring
  · rintro ⟨ε, γ, μ, c, hε, hγ, hμ, hPP, rfl⟩
    have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
    have hεP : (ε:ℂ) • phiE ε γ P = μ ^ 2 • P := by
      conv_rhs => rw [← hPP]
      rw [smul_smul, mul_inv_cancel₀ hμ2, one_smul]
    rw [← lsm, ← lin]
    obtain ⟨-, k, hk⟩ := piJ_spec 0 P m0 d j0 hP hd hJ (μ⁻¹ • phiE ε γ Q + c • DL 0 (DL 0 P))
    refine ⟨ε, γ, μ, c, -k, hε, hγ, hμ, hPP.symm, ?_⟩
    rw [hk, hεP]
    simp only [lmul_smul_left, lmul_neg_r, map_smul, map_neg, lmul_comm k P]
    ext N
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.neg_apply]
    field_simp
    ring

lemma zpow_eq_finite (n : ℤ) (hn : n ≠ 0) (x : ℂ) : Set.Finite {γ : ℂ | γ ^ n = x} := by
  rcases lt_or_gt_of_ne hn with h | h
  · apply Set.Finite.subset (Polynomial.nthRootsFinset (-n).toNat x⁻¹).finite_toSet
    intro γ hγ
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by omega) x⁻¹, ← zpow_natCast,
      show (((-n).toNat : ℕ) : ℤ) = -n by omega, zpow_neg, hγ]
  · apply Set.Finite.subset (Polynomial.nthRootsFinset n.toNat x).finite_toSet
    intro γ hγ
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by omega) x, ← zpow_natCast,
      show ((n.toNat : ℕ) : ℤ) = n by omega]
    exact hγ

/-- Theorem thm:classcirc (B)(iv): the group `G_P = {(ε,γ,μ) : εμ^{-2}φ_{ε,γ}(P) = P}` is finite. -/
theorem classcirc_GP_finite (P : ℤ →₀ ℂ) (m0 d : ℤ) (hP : HasWin P m0 d) (hd : 1 ≤ d) :
    Set.Finite {x : ℤ × ℂ × ℂ | (x.1 = 1 ∨ x.1 = -1) ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
      (x.2.2 ^ 2)⁻¹ • ((x.1:ℂ) • phiE x.1 x.2.1 P) = P} := by
  obtain ⟨h1, h2, h3⟩ := hP
  have coef : ∀ (ε : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) → (μ ^ 2)⁻¹ • ((ε:ℂ) • phiE ε γ P) = P →
      ∀ j, (μ ^ 2)⁻¹ * (ε * (γ ^ j * P j)) = P (ε * j) := by
    intro ε γ μ hε h j
    have := congrArg (fun Y : ℤ →₀ ℂ => Y (ε * j)) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    rwa [phiE_apply_mul ε hε γ P j] at this
  set R : ℂ := (P (-m0) / P m0) ^ 2
  have hΓ2 : Set.Finite {γ : ℂ | m0 ≠ 0 ∧ γ ^ (2 * m0) = R} := by
    by_cases hm0 : m0 = 0
    · exact Set.Finite.subset Set.finite_empty (fun γ hγ => hγ.1 hm0)
    · exact (zpow_eq_finite (2 * m0) (by omega) R).subset (fun γ hγ => hγ.2)
  have hS : Set.Finite (({-1, 1} : Set ℤ) ×ˢ (({γ : ℂ | γ ^ d = 1} ∪ {γ : ℂ | m0 ≠ 0 ∧ γ ^ (2 * m0) = R}) ×ˢ
      ({μ : ℂ | μ ^ (2 * d) = 1} ∪ {μ : ℂ | μ ^ (4:ℤ) = 1}))) :=
    Set.Finite.prod (by simp) (Set.Finite.prod ((zpow_eq_finite d (by omega) 1).union hΓ2)
      ((zpow_eq_finite (2 * d) (by omega) 1).union (zpow_eq_finite 4 (by norm_num) 1)))
  refine hS.subset ?_
  rintro ⟨ε, γ, μ⟩ ⟨hε, hγ, hμ, h⟩
  have c := coef ε γ μ hε h
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  set u := (μ ^ 2)⁻¹ with hu_def
  have hu : μ ^ 2 * u = 1 := mul_inv_cancel₀ hμ2
  simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_setOf_eq]
  rcases hε with rfl | rfl
  · have e1 : γ ^ m0 = μ ^ 2 := by
      have := c m0; simp only [Int.cast_one, one_mul] at this
      have : γ ^ m0 * P m0 = μ ^ 2 * P m0 := by linear_combination (μ ^ 2) * this - (γ ^ m0 * P m0) * hu
      exact mul_right_cancel₀ h1 this
    have e2 : γ ^ (m0 + d) = μ ^ 2 := by
      have := c (m0 + d); simp only [Int.cast_one, one_mul] at this
      have : γ ^ (m0 + d) * P (m0 + d) = μ ^ 2 * P (m0 + d) := by
        linear_combination (μ ^ 2) * this - (γ ^ (m0 + d) * P (m0 + d)) * hu
      exact mul_right_cancel₀ h2 this
    have gd : γ ^ d = 1 := by
      rw [zpow_add₀ hγ, e1] at e2
      exact mul_left_cancel₀ hμ2 (by rw [mul_one]; exact e2)
    refine ⟨Or.inr rfl, Or.inl gd, Or.inl ?_⟩
    rw [zpow_mul, zpow_ofNat, ← e1, ← zpow_mul, mul_comm, zpow_mul, gd, one_zpow]
  · have a1 : P (-m0) = -(u * (γ ^ m0 * P m0)) := by
      have := c m0; rw [show (-1:ℤ) * m0 = -m0 by ring] at this; push_cast at this
      linear_combination -this
    have a2 : P m0 = -(u * (γ ^ (-m0) * P (-m0))) := by
      have := c (-m0); rw [show (-1:ℤ) * -m0 = m0 by ring] at this; push_cast at this
      linear_combination -this
    have a3 : P (-(m0 + d)) = -(u * (γ ^ (m0 + d) * P (m0 + d))) := by
      have := c (m0 + d); rw [show (-1:ℤ) * (m0 + d) = -(m0 + d) by ring] at this; push_cast at this
      linear_combination -this
    have hu0 : u ≠ 0 := inv_ne_zero hμ2
    have hn : P (-m0) ≠ 0 := by
      rw [a1]; exact neg_ne_zero.2 (mul_ne_zero hu0 (mul_ne_zero (zpow_ne_zero _ hγ) h1))
    have hn' : P (-(m0 + d)) ≠ 0 := by
      rw [a3]; exact neg_ne_zero.2 (mul_ne_zero hu0 (mul_ne_zero (zpow_ne_zero _ hγ) h2))
    have hm0 : m0 < 0 := by have := h3 _ hn'; omega
    have g : γ ^ m0 * γ ^ (-m0) = 1 := by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hγ)]
    have hu2 : u ^ 2 = 1 := by
      have : u ^ 2 * P (-m0) = P (-m0) := by
        linear_combination (-1:ℂ) * a1 + (u * γ ^ m0) * a2 - (u ^ 2 * P (-m0)) * g
      exact mul_right_cancel₀ hn (by rw [one_mul]; exact this)
    have hμ4 : (μ ^ 2) ^ 2 = 1 := by
      have : (μ ^ 2 * u) ^ 2 = 1 := by rw [hu, one_pow]
      rw [mul_pow, hu2, mul_one] at this; exact this
    have hx : γ ^ m0 * P m0 = -(μ ^ 2 * P (-m0)) := by
      linear_combination (μ ^ 2) * a1 - (γ ^ m0 * P m0) * hu
    refine ⟨Or.inl rfl, Or.inr ⟨by omega, ?_⟩, Or.inr ?_⟩
    · rw [show 2 * m0 = m0 * 2 by ring, zpow_mul, zpow_ofNat]
      simp only [R]
      rw [div_pow, eq_div_iff (pow_ne_zero 2 h1)]
      linear_combination (γ ^ m0 * P m0 - μ ^ 2 * P (-m0)) * hx + P (-m0) ^ 2 * hμ4
    · rw [zpow_ofNat, show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ4]

end Wab
