/-
  PART 5, §2: the Witt algebra on `ℂ[t^{±1}]`.
  * the bracket `wb`, Jacobi, Lemma lem:Rw for `Witt`;
  * Lemma lem:commutant for the Witt algebra;
  * units of `ℂ[t^{±1}]` are monomials;
  * Proposition prop:WittQAut, necessity (cited: Theorem thm:WittQDer = `HWittQDer`,
    automorphisms of the Witt algebra [bav16] = `HAutWitt`).
-/
import WabLean.P5QAutm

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

/-- the bracket of the Witt algebra on `ℂ[t^{±1}]`: `[P,Q] = D_0(P)Q - PD_0(Q)` -/
noncomputable def wb : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  ((br 0 0).compl₁₂ witt witt).compr₂ wpL

lemma br_witt_witt (a b : ℂ) (P Q : ℤ →₀ ℂ) : br a b (witt P) (witt Q) = witt (wb P Q) := by
  have key : ∀ a b : ℂ, br a b (witt P) (witt Q) = witt (wpL (br a b (witt P) (witt Q))) ∧
      wpL (br a b (witt P) (witt Q)) = wpL (br 0 0 (witt P) (witt Q)) := by
    intro a b
    constructor
    · conv_lhs => rw [decompL (br a b (witt P) (witt Q))]
      rw [ipL_of_W _ (DI_br_ww a b P Q), map_zero, add_zero]
    · wind P i c => wind Q j d => ext N; simp [wpL_apply, brB, single_apply]
  rw [(key a b).1, (key a b).2]; rfl

lemma wb_single (n m : ℤ) : wb (single n 1) (single m 1) = single (n + m) ((n:ℂ) - m) := by
  apply witt_injective; rw [← br_witt_witt 0 0]; simp [brB]

lemma wb_antisymm (P Q : ℤ →₀ ℂ) : wb P Q = - wb Q P := by
  apply witt_injective; rw [map_neg, ← br_witt_witt 0 0, ← br_witt_witt 0 0, br_antisymm]

/-- `ad u` is a derivation of the Witt algebra (Jacobi). -/
lemma wb_der (u P Q : ℤ →₀ ℂ) : wb u (wb P Q) = wb (wb u P) Q + wb P (wb u Q) := by
  apply witt_injective
  simp only [map_add, ← br_witt_witt 0 0]
  exact der_ad 0 0 (witt u) (witt P) (witt Q)

/-- Lemma lem:Rw (third identity) for `Witt`. -/
lemma wb_Rw3 (u w x : ℤ →₀ ℂ) :
    wb u (lmul w x) - lmul w (wb u x) = lmul (wb u w - lmul w (wb u (single 0 1))) x := by
  apply witt_injective
  have := lem_Rw_3 0 (witt u) (witt w) (witt x)
  have hL0 : L 0 = witt (single 0 1) := by simp [L]
  rw [hL0] at this
  simp only [st_ww, br_witt_witt, map_sub, LinearMap.sub_apply, lmul_sub_left] at this ⊢
  exact this

/-- Lemma lem:Rw (second identity) for `Witt`: `[wx,wy] = w²[x,y]`. -/
lemma wb_Rw2 (w x y : ℤ →₀ ℂ) : wb (lmul w x) (lmul w y) = lmul (lmul w w) (wb x y) := by
  apply witt_injective
  have := lem_Rw_2 0 (witt w) (witt x) (witt y)
  simp only [st_ww, br_witt_witt] at this
  exact this

lemma wb_coef (n : ℤ) (y : ℤ →₀ ℂ) (N : ℤ) :
    wb (single n 1) y N = ((n:ℂ) - ((N - n : ℤ) : ℂ)) * y (N - n) := by
  have := cL_false 0 n (witt y) N
  rw [show L n = witt (single n 1) by simp [L], br_witt_witt, witt_apply_false, witt_apply_false] at this
  exact this

/-! ### Lemma lem:commutant for the Witt algebra -/

/-- Lemma lem:commutant for `Witt` (steps (1), (2) of the proof in the paper). -/
theorem witt_commutant (H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
    (hH : ∀ u, ∃ v, ∀ x, wb u (H x) - H (wb u x) = lmul v x) :
    ∀ x, H x = lmul (H (single 0 1)) x := by
  set h := H (single 0 1)
  set K : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := H - lmulR h
  have hK0 : K (single 0 1) = 0 := by simp [K, lmulR_apply, lmul_comm _ (single 0 1), lmul_one_left, h]
  have hK : ∀ u, ∃ v, ∀ x, wb u (K x) - K (wb u x) = lmul v x := by
    intro u
    obtain ⟨v, hv⟩ := hH u
    refine ⟨v - (wb u h - lmul h (wb u (single 0 1))), fun x => ?_⟩
    have := wb_Rw3 u h x
    simp only [K, LinearMap.sub_apply, map_sub, lmulR_apply, lmul_comm _ h] at this ⊢
    rw [lmul_sub_left, ← this, ← hv x]; abel
  have E : ∀ u x, wb u (K x) - K (wb u x) = - lmul (K (wb u (single 0 1))) x := by
    intro u x
    obtain ⟨v, hv⟩ := hK u
    have h0 := hv (single 0 1)
    rw [hK0, map_zero, zero_sub, lmul_comm, lmul_one_left] at h0
    rw [hv x, ← h0, lmul_neg_left]
  have Ec : ∀ u x N, wb u (K x) N - K (wb u x) N = - lmul (K (wb u (single 0 1))) x N := by
    intro u x N; have := congrArg (fun z : ℤ →₀ ℂ => z N) (E u x); simpa using this
  have Kf : ∀ (i : ℤ) (c : ℂ), K (single i c) = c • K (single i 1) := by
    intro i c; rw [← Finsupp.smul_single_one, map_smul]
  -- step (1)
  have S1 : ∀ m N : ℤ, ((m:ℂ) - N) * K (single m 1) N = 0 := by
    intro m N
    have e := Ec (single 0 1) (single m 1) N
    rw [wb_single, wb_single, wb_coef, Kf (0 + m) (((0:ℤ):ℂ) - m)] at e
    simp only [zero_add, Int.cast_zero, sub_self, single_zero, map_zero, lmul_zero_left,
      Finsupp.coe_zero, Pi.zero_apply, neg_zero, sub_zero, zero_sub, Finsupp.smul_apply,
      smul_eq_mul] at e
    push_cast at e
    linear_combination e
  -- step (2)
  have kap : ∀ n : ℤ, K (single n 1) n = 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; rw [hK0]; rfl
    have e := Ec (single n 1) (single n 1) (n + n)
    rw [wb_single, wb_single, wb_coef, Kf (n + n) ((n:ℂ) - n), Kf (n + 0) ((n:ℂ) - ((0:ℤ):ℂ)),
      lmul_smul_left, lmul_comm _ (single n 1)] at e
    simp only [sub_self, zero_smul, Finsupp.coe_zero, Pi.zero_apply, sub_zero, add_zero,
      add_sub_cancel_right, Int.cast_zero, Finsupp.smul_apply, smul_eq_mul, lmul_single_left,
      one_mul] at e
    push_cast at e
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have : (n:ℂ) * K (single n 1) n = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left hn'
  have KL : ∀ m : ℤ, K (single m 1) = 0 := by
    intro m; ext N
    by_cases hN : N = m
    · subst hN; exact kap N
    · have hmN : (m:ℂ) - N ≠ 0 := by
        intro h0; apply hN; exact_mod_cast (show (N:ℂ) = m by linear_combination -h0)
      exact (mul_eq_zero.1 (S1 m N)).resolve_left hmN
  have Kz : K = 0 := by
    apply Finsupp.lhom_ext; intro n c
    have : single n c = c • single n (1:ℂ) := by simp
    rw [this, map_smul, KL, smul_zero]; rfl
  intro x
  have := congrArg (fun F => F x) Kz
  simp only [K, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero, lmulR_apply] at this
  rw [this, lmul_comm]

/-! ### Units of `ℂ[t^{±1}]` -/

lemma dtop_one : dtop (single 0 (1:ℂ)) = 0 := by
  have := (dtop_spec (single 0 (1:ℂ)) (by simp)).1
  by_contra h; apply this; simp [single_apply, Ne.symm h]
lemma dbot_one : dbot (single 0 (1:ℂ)) = 0 := by
  have := (dbot_spec (single 0 (1:ℂ)) (by simp)).1
  by_contra h; apply this; simp [single_apply, Ne.symm h]

/-- the units of `ℂ[t^{±1}]` are the monomials `ct^j`, `c ≠ 0`. -/
theorem unit_monomial (h x : ℤ →₀ ℂ) (hx : lmul h x = single 0 1) :
    ∃ (j : ℤ) (c : ℂ), c ≠ 0 ∧ h = single j c := by
  have hh : h ≠ 0 := by rintro rfl; rw [lmul_zero_left] at hx; exact (single_ne_zero.2 one_ne_zero) hx.symm
  have hx0 : x ≠ 0 := by rintro rfl; rw [lmul_zero_right] at hx; exact (single_ne_zero.2 one_ne_zero) hx.symm
  have t := dtop_lmul h x hh hx0
  have b := dbot_lmul h x hh hx0
  rw [hx, dtop_one] at t; rw [hx, dbot_one] at b
  have := dbot_le_dtop h hh; have := dbot_le_dtop x hx0
  have heq : dbot h = dtop h := by omega
  refine ⟨dtop h, h (dtop h), (dtop_spec h hh).1, ?_⟩
  ext N
  by_cases hN : h N = 0
  · rw [hN, single_apply]; split_ifs with h' <;> simp_all
  · have := (dtop_spec h hh).2 N hN; have := (dbot_spec h hh).2 N hN
    rw [show N = dtop h by omega]; simp

/-! ### Proposition prop:WittQAut, necessity -/

/-- Theorem thm:WittQDer (cited, [kks26, Thm 7]), "⇒". -/
def HWittQDer : Prop :=
  ∀ D G : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ), (∀ P Q, D (wb P Q) = wb (G P) Q + wb P (G Q)) →
    ∃ p v : ℤ →₀ ℂ, ∀ P, G P = wb p P + lmul v P ∧ D P = wb p P + (2:ℂ) • lmul v P

/-- the automorphisms of the Witt algebra (cited, [bav16]): `L_n ↦ εγ^nL_{εn}`. -/
def HAutWitt : Prop :=
  ∀ f : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ), Function.Bijective f → (∀ P Q, f (wb P Q) = wb (f P) (f Q)) →
    ∃ (ε : ℤ) (γ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ ∀ P, f P = (ε:ℂ) • phiE ε γ P

/-- Proposition prop:WittQAut, necessity: every quasi-automorphism `(𝖠̄, F̄)` of the Witt algebra is
`F̄(L_n) = λεγ^nL_{εn+k}`, `𝖠̄(L_n) = λ²εγ^nL_{εn+2k}`. -/
theorem wittQAut_nec (HQ : HWittQDer) (HA : HAutWitt) (Ab Fb : (ℤ →₀ ℂ) ≃ₗ[ℂ] (ℤ →₀ ℂ))
    (h : ∀ P Q, Ab (wb P Q) = wb (Fb P) (Fb Q)) :
    ∃ (lam γ : ℂ) (k ε : ℤ), lam ≠ 0 ∧ γ ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ ∀ n : ℤ,
      Fb (single n 1) = single (ε * n + k) (lam * ε * γ ^ n) ∧
      Ab (single n 1) = single (ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n) := by
  set H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := Fb.toLinearMap ∘ₗ Ab.symm.toLinearMap
  -- Lemma lem:conj (B)
  have conj : ∀ u, ∀ P Q, (wb u ∘ₗ H) (wb P Q) = wb ((H ∘ₗ wb u) P) Q + wb P ((H ∘ₗ wb u) Q) := by
    intro u P Q
    obtain ⟨u0, rfl⟩ := Fb.surjective u
    obtain ⟨x0, rfl⟩ := Fb.surjective P
    obtain ⟨y0, rfl⟩ := Fb.surjective Q
    have e : ∀ p q, Ab.symm (wb (Fb p) (Fb q)) = wb p q := fun p q => by
      rw [← h, LinearEquiv.symm_apply_apply]
    simp only [H, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
    rw [← h, ← h, ← h, ← map_add, wb_der]
  have hcomm : ∀ u, ∃ v, ∀ x, wb u (H x) - H (wb u x) = lmul v x := by
    intro u
    obtain ⟨p, v, hv⟩ := HQ _ _ (conj u)
    refine ⟨v, fun x => ?_⟩
    have e1 := (hv x).2; have e2 := (hv x).1
    simp only [LinearMap.comp_apply] at e1 e2
    rw [e1, e2]; module
  have hH := witt_commutant H hcomm
  set h0 := H (single 0 1)
  obtain ⟨x1, hx1⟩ : ∃ x1, H x1 = single 0 1 := ⟨Ab (Fb.symm (single 0 1)), by simp [H]⟩
  have hinv : lmul h0 x1 = single 0 1 := by rw [← hH, hx1]
  obtain ⟨j, c, hc, hh0⟩ := unit_monomial h0 x1 hinv
  have hx1v : x1 = single (-j) c⁻¹ := by
    apply lmul_cancel_left h0 _ _ (by rw [hh0]; exact single_ne_zero.2 hc)
    rw [hinv, hh0, lmul_single_single, add_neg_cancel, mul_inv_cancel₀ hc]
  have hF : ∀ x, Fb x = lmul h0 (Ab x) := by intro x; rw [← hH]; simp [H]
  have hA : ∀ P Q, Ab (wb P Q) = lmul (lmul h0 h0) (wb (Ab P) (Ab Q)) := by
    intro P Q; rw [h, hF, hF, wb_Rw2]
  -- `f = R_{h²}𝖠̄` is an automorphism of the Witt algebra
  set f : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := lmulR (lmul h0 h0) ∘ₗ Ab.toLinearMap
  have hfapp : ∀ P, f P = lmul (lmul h0 h0) (Ab P) := by
    intro P; simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, lmulR_apply, lmul_comm]
  have e2 : lmul (lmul x1 x1) (lmul h0 h0) = single 0 1 := by
    rw [lmul_assoc, ← lmul_assoc x1 h0 h0, lmul_comm x1 h0, hinv, lmul_one_left, lmul_comm, hinv]
  have hf_hom : ∀ P Q, f (wb P Q) = wb (f P) (f Q) := by
    intro P Q; rw [hfapp, hfapp, hfapp, hA, wb_Rw2, ← lmul_assoc]
  have hf_bij : Function.Bijective f := by
    constructor
    · intro P Q hPQ
      rw [hfapp, hfapp] at hPQ
      have := congrArg (lmul (lmul x1 x1)) hPQ
      rw [← lmul_assoc (lmul x1 x1) (lmul h0 h0) (Ab P), ← lmul_assoc (lmul x1 x1) (lmul h0 h0) (Ab Q),
        e2, lmul_one_left, lmul_one_left] at this
      exact Ab.injective this
    · intro y
      refine ⟨Ab.symm (lmul (lmul x1 x1) y), ?_⟩
      rw [hfapp, LinearEquiv.apply_symm_apply, ← lmul_assoc, lmul_comm (lmul h0 h0), e2, lmul_one_left]
  obtain ⟨ε, γ, hε, hγ, hfε⟩ := HA f hf_bij hf_hom
  have hAb : ∀ P, Ab P = lmul (lmul x1 x1) (f P) := by
    intro P; rw [hfapp, ← lmul_assoc, e2, lmul_one_left]
  refine ⟨c⁻¹, γ, -j, ε, inv_ne_zero hc, hγ, hε, fun n => ⟨?_, ?_⟩⟩
  · rw [hF, hAb, ← lmul_assoc, ← lmul_assoc, hinv, lmul_one_left, hfε, hx1v, phiE_single,
      smul_single, lmul_single_single]
    congr 1
    · ring
    · simp only [smul_eq_mul]; ring
  · rw [hAb, hfε, hx1v, phiE_single, smul_single, lmul_single_single, lmul_single_single]
    congr 1
    · ring
    · simp only [smul_eq_mul]; ring

end Wab
