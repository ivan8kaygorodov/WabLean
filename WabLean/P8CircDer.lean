/-
  PART 8: Example ex:circ-der in full: the conditions (A), (B), (C) for
  `d = ad(p+kη) + νD_I + cE` to be a derivation of `(W(0,1), ∘_w)`, and the dimensions
  `4`, `3`, `3` of `Der(W(0,1), ∘_w)` (given the cited Theorem thm:LieDer as `HDerG 0 1`).
-/
import WabLean.P8Psi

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

/-- `d = ad(p + kη) + νD_I + cE`, `E = O_3`, in `W(0,1)` -/
noncomputable def dform (p k : ℤ →₀ ℂ) (ν c : ℂ) : W →ₗ[ℂ] W :=
  br 0 1 (witt p + eta k) + ν • DI + c • Opow 0 2

lemma brw_L_false (p : ℤ →₀ ℂ) (n j : ℤ) :
    (br 0 1 (witt p) (L n)) (false, j) = ((j:ℂ) - 2 * n) * p (j - n) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single e x =>
    simp [L, brB, single_apply]
    split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | (subst_vars; push_cast; ring1) | simp

lemma brw_L_true (p : ℤ →₀ ℂ) (n j : ℤ) : (br 0 1 (witt p) (L n)) (true, j) = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single e x => simp [L, brB, single_apply]

lemma bre_L_true (k : ℤ →₀ ℂ) (n j : ℤ) :
    (br 0 1 (eta k) (L n)) (true, j) = (j:ℂ) * k (j - n) := by
  induction k using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single e x =>
    simp [eta, L, brB, single_apply]
    split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | (subst_vars; push_cast; ring1) | simp

lemma bre_L_false (k : ℤ →₀ ℂ) (n j : ℤ) : (br 0 1 (eta k) (L n)) (false, j) = 0 := by
  induction k using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single e x => simp [eta, L, brB, single_apply]

lemma brw_I_true (p : ℤ →₀ ℂ) (n j : ℤ) :
    (br 0 1 (witt p) (I n)) (true, j) = -(j:ℂ) * p (j - n) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single e x =>
    simp [I, brB, single_apply]
    split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | (subst_vars; push_cast; ring1) | simp

lemma brw_I_false (p : ℤ →₀ ℂ) (n j : ℤ) : (br 0 1 (witt p) (I n)) (false, j) = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single e x => simp [I, brB, single_apply]

lemma bre_I (k : ℤ →₀ ℂ) (n : ℤ) : br 0 1 (eta k) (I n) = 0 := by
  induction k using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, add_zero]
  | single e x => simp [eta, I, brB]

lemma dformL_false (p k : ℤ →₀ ℂ) (ν c : ℂ) (n j : ℤ) :
    (dform p k ν c (L n)) (false, j) = ((j:ℂ) - 2 * n) * p (j - n) := by
  simp only [dform, LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.add_apply,
    Finsupp.smul_apply, brw_L_false, bre_L_false]
  simp [L, DI, ofB, Opow, single_apply]

lemma dformL_true (p k : ℤ →₀ ℂ) (ν c : ℂ) (n j : ℤ) :
    (dform p k ν c (L n)) (true, j) = (j:ℂ) * k (j - n) + (if j = n then c * (n:ℂ)^2 else 0) := by
  simp only [dform, LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.add_apply,
    Finsupp.smul_apply, brw_L_true, bre_L_true]
  simp [L, DI, ofB, Opow, single_apply]
  split_ifs <;> simp_all

lemma dformI_false (p k : ℤ →₀ ℂ) (ν c : ℂ) (n j : ℤ) : (dform p k ν c (I n)) (false, j) = 0 := by
  simp only [dform, LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.add_apply,
    Finsupp.smul_apply, brw_I_false, bre_I]
  simp [I, DI, ofB, Opow, single_apply]

lemma dformI_true (p k : ℤ →₀ ℂ) (ν c : ℂ) (n j : ℤ) :
    (dform p k ν c (I n)) (true, j) = -(j:ℂ) * p (j - n) + (if j = n then ν else 0) := by
  simp only [dform, LinearMap.add_apply, LinearMap.smul_apply, map_add, Finsupp.add_apply,
    Finsupp.smul_apply, brw_I_true, bre_I]
  simp [I, DI, ofB, Opow, single_apply]
  split_ifs <;> simp_all

/-! ### `dform` is linear and injective in its parameters -/

lemma dform_add (p k p' k' : ℤ →₀ ℂ) (ν c ν' c' : ℂ) :
    dform p k ν c + dform p' k' ν' c' = dform (p + p') (k + k') (ν + ν') (c + c') := by
  simp only [dform, map_add, add_smul]; abel

lemma dform_smul (g : ℂ) (p k : ℤ →₀ ℂ) (ν c : ℂ) :
    g • dform p k ν c = dform (g • p) (g • k) (g * ν) (g * c) := by
  simp only [dform, map_add, map_smul, smul_add, smul_smul]

lemma dform_inj (P K : ℤ →₀ ℂ) (N C : ℂ) (h : dform P K N C = 0) : P = 0 ∧ K = 0 ∧ N = 0 ∧ C = 0 := by
  have hf : ∀ n j : ℤ, ((j:ℂ) - 2 * n) * P (j - n) = 0 := fun n j => by
    rw [← dformL_false P K N C, h]; simp
  have ht : ∀ n j : ℤ, (j:ℂ) * K (j - n) + (if j = n then C * (n:ℂ)^2 else 0) = 0 := fun n j => by
    rw [← dformL_true P K N C, h]; simp
  have hi : ∀ n j : ℤ, -(j:ℂ) * P (j - n) + (if j = n then N else 0) = 0 := fun n j => by
    rw [← dformI_true P K N C, h]; simp
  have hP : P = 0 := by
    ext e
    by_cases he : e = 0
    · subst he; have := hf 1 1; norm_num at this; simpa using this
    · have := hf 0 e; simp only [Int.cast_zero, mul_zero, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast he)
  have hC : C = 0 ∧ K 0 = 0 := by
    have h1 := ht 1 1; have h2 := ht 2 2
    simp at h1 h2
    exact ⟨by linear_combination h2 / 2 - h1, by linear_combination 2 * h1 - h2 / 2⟩
  refine ⟨hP, ?_, ?_, hC.1⟩
  · ext e
    by_cases he : e = 0
    · subst he; simpa using hC.2
    · have := ht 0 e; simp [he] at this
      simpa using this
  · have := hi 0 0; simpa using this

lemma dform_der (p k : ℤ →₀ ℂ) (ν c : ℂ) : IsDer 0 1 (dform p k ν c) := by
  have hO : IsDer 0 1 (Opow 0 2) := by simpa using der_O3 0
  exact isDerB_add _ _ _ _ (isDerB_add _ _ _ _ (der_ad _ _ _) (isDerB_smul _ _ _ _ (der_DI _ _)))
    (isDerB_smul _ _ _ _ hO)

lemma dform_circ_iff (p k : ℤ →₀ ℂ) (ν c : ℂ) (w : W) (hw : w ≠ 0) :
    IsDerM 0 1 (circ 0 w) (dform p k ν c) ↔ dform p k ν c w = (2 * ν) • w := by
  have := TPdelta_Aiii 0 ν p k (c • Opow 0 2) (fun x => by simp [epsA_O3]) w hw
  simp only [Int.cast_zero] at this
  exact ⟨fun h => this.1 h.2, fun h => ⟨dform_der p k ν c, this.2 h⟩⟩

/-- every derivation of `W(0,1)` is some `dform` (the cited Theorem thm:LieDer). -/
lemma der_form (HD : HDerG 0 1) (d : W →ₗ[ℂ] W) (hd : IsDer 0 1 d) :
    ∃ p k ν c, d = dform p k ν c := by
  obtain ⟨p, k, ν, O, hO, hdO⟩ := HD d hd
  rcases hO with rfl | ⟨A0, hA0, (⟨hb, -⟩ | ⟨-, β, rfl⟩ | ⟨hb, -⟩)⟩
  · exact ⟨p, k, ν, 0, LinearMap.ext fun x => by simp [dform, hdO]⟩
  · norm_num at hb
  · have : A0 = 0 := by exact_mod_cast hA0.symm
    subst this
    exact ⟨p, k, ν, β, LinearMap.ext fun x => by simp [dform, hdO]⟩
  · norm_num at hb

/-- `Der(W(0,1), ∘_w)` as a subspace of `End W` -/
noncomputable def derCircSub (w : W) : Submodule ℂ (W →ₗ[ℂ] W) where
  carrier := {d | IsDerM 0 1 (circ 0 w) d}
  zero_mem' := ⟨fun x y => by simp, fun x y => by simp⟩
  add_mem' := by
    intro d e hd he
    exact ⟨isDerB_add _ _ _ _ hd.1 he.1, fun x y => by
      simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, hd.2, he.2]; abel⟩
  smul_mem' := by
    intro c d hd
    exact ⟨isDerB_smul _ _ _ _ hd.1, fun x y => by
      simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hd.2, smul_add]⟩

lemma smulL_false (c : ℂ) (m j : ℤ) : (c • L m) (false, j) = if j = m then c else 0 := by
  simp [L, single_apply, eq_comm]
lemma smulL_true (c : ℂ) (m j : ℤ) : (c • L m) (true, j) = 0 := by simp [L]
lemma smulI_false (c : ℂ) (m j : ℤ) : (c • I m) (false, j) = 0 := by simp [I]
lemma smulI_true (c : ℂ) (m j : ℤ) : (c • I m) (true, j) = if j = m then c else 0 := by
  simp [I, single_apply, eq_comm]

lemma W_ext_iff (v w : W) : v = w ↔ (∀ j, v (false, j) = w (false, j)) ∧ ∀ j, v (true, j) = w (true, j) := by
  constructor
  · rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨h1, h2⟩; ext ⟨t, j⟩; rcases t with _ | _
    · exact h1 j
    · exact h2 j

lemma span_of_eq {ι : Type*} [Fintype ι] (v : ι → (W →ₗ[ℂ] W)) (S : Submodule ℂ (W →ₗ[ℂ] W))
    (h1 : ∀ i, v i ∈ S) (h2 : ∀ d ∈ S, ∃ g : ι → ℂ, ∑ i, g i • v i = d) :
    S = Submodule.span ℂ (Set.range v) := by
  apply le_antisymm
  · intro d hd; obtain ⟨g, hg⟩ := h2 d hd
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨g, hg⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h1 i

/-! ### Case (A): `w = L_m`, `m ≥ 1` -/

/-- Example ex:circ-der (A): the conditions. -/
theorem circ_der_A_cond (m : ℤ) (hm : 1 ≤ m) (p k : ℤ →₀ ℂ) (ν c : ℂ) :
    IsDerM 0 1 (circ 0 (L m)) (dform p k ν c) ↔
      (-(m:ℂ) * p 0 = 2 * ν ∧ k 0 = -(c * m) ∧ (∀ e, e ≠ 0 → e ≠ m → p e = 0) ∧
        ∀ e, e ≠ 0 → e ≠ -m → k e = 0) := by
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [dform_circ_iff _ _ _ _ _ (by simp [L]), W_ext_iff]
  simp only [dformL_false, dformL_true, smulL_false, smulL_true]
  constructor
  · rintro ⟨hf, ht⟩
    refine ⟨?_, ?_, fun e he1 he2 => ?_, fun e he1 he2 => ?_⟩
    · have := hf m; simp at this; linear_combination this
    · have := ht m; simp at this
      have h' : (m:ℂ) * (k 0 + c * m) = 0 := by linear_combination this
      linear_combination (mul_eq_zero.1 h').resolve_left hm0
    · have := hf (e + m)
      rw [if_neg (by omega), show e + m - m = e by ring] at this
      push_cast at this
      exact (mul_eq_zero.1 this).resolve_left (by
        intro h; apply he2; exact_mod_cast (show (e:ℂ) = m by linear_combination h))
    · have := ht (e + m)
      rw [if_neg (by omega), add_zero, show e + m - m = e by ring] at this
      exact (mul_eq_zero.1 this).resolve_left (by
        intro h
        have := Int.cast_eq_zero.1 (by exact_mod_cast h : ((e + m : ℤ) : ℂ) = 0); omega)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = m
      · subst hj; simp; linear_combination h1
      · rw [if_neg hj]
        by_cases hj2 : j - m = m
        · have : (j:ℂ) = 2 * m := by exact_mod_cast (show j = 2 * m by omega)
          rw [this]; ring
        · rw [h3 _ (by omega) hj2, mul_zero]
    · by_cases hj : j = m
      · subst hj; simp [h2]; ring
      · rw [if_neg hj, add_zero]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [h4 _ (by omega) (by omega), mul_zero]

/-- the four derivations of (A) as `dform`s -/
noncomputable def vA (m : ℤ) : Fin 4 → (W →ₗ[ℂ] W) :=
  ![dform (single 0 1) 0 (-(m:ℂ)/2) 0, dform (single m 1) 0 0 0, dform 0 (single (-m) 1) 0 0,
    dform 0 (single 0 (-(m:ℂ))) 0 1]

lemma eta_single' (j : ℤ) (c : ℂ) : eta (single j c) = c • I j := by simp [eta, I]

/-- they are `ad L_0 - (m/2)D_I`, `ad L_m`, `ad I_{-m}`, `E - m ad I_0` -/
theorem vA_eq (m : ℤ) : vA m 0 = br 0 1 (L 0) - ((m:ℂ)/2) • DI ∧ vA m 1 = br 0 1 (L m) ∧
    vA m 2 = br 0 1 (I (-m)) ∧ vA m 3 = Opow 0 2 - (m:ℂ) • br 0 1 (I 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [vA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, dform, witt_single', eta_single', map_zero,
      map_smul, zero_add, add_zero, zero_smul, one_smul] <;> module

theorem circ_der_A_span (HD : HDerG 0 1) (m : ℤ) (hm : 1 ≤ m) :
    derCircSub (L m) = Submodule.span ℂ (Set.range (vA m)) := by
  have hm0 : m ≠ 0 := by omega
  apply span_of_eq
  · intro i; fin_cases i
    · show IsDerM 0 1 (circ 0 (L m)) (dform (single 0 1) 0 (-(m:ℂ)/2) 0)
      rw [circ_der_A_cond m hm]
      refine ⟨by simp; ring, by simp, fun e h1 h2 => by simp [single_apply, Ne.symm h1], fun e h1 h2 => by simp⟩
    · show IsDerM 0 1 (circ 0 (L m)) (dform (single m 1) 0 0 0)
      rw [circ_der_A_cond m hm]
      refine ⟨by simp [single_apply, hm0], by simp, fun e h1 h2 => by simp [single_apply, Ne.symm h2], fun e h1 h2 => by simp⟩
    · show IsDerM 0 1 (circ 0 (L m)) (dform 0 (single (-m) 1) 0 0)
      rw [circ_der_A_cond m hm]
      refine ⟨by simp, by simp [single_apply, hm0], fun e h1 h2 => by simp, fun e h1 h2 => by simp [single_apply, Ne.symm h2]⟩
    · show IsDerM 0 1 (circ 0 (L m)) (dform 0 (single 0 (-(m:ℂ))) 0 1)
      rw [circ_der_A_cond m hm]
      refine ⟨by simp, by simp, fun e h1 h2 => by simp, fun e h1 h2 => by simp [single_apply, Ne.symm h1]⟩
  · intro d hd
    obtain ⟨p, k, ν, c, rfl⟩ := der_form HD d hd.1
    obtain ⟨h1, h2, h3, h4⟩ := (circ_der_A_cond m hm p k ν c).1 hd
    refine ⟨![p 0, p m, k (-m), c], ?_⟩
    simp only [Fin.sum_univ_four, vA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, dform_smul, dform_add]
    congr 1
    · ext e; simp [single_apply]
      by_cases e0 : e = 0
      · subst e0; simp [hm0, Ne.symm hm0]
      by_cases em : e = m
      · subst em; simp [hm0, Ne.symm hm0]
      · simp [Ne.symm e0, Ne.symm em, h3 e e0 em]
    · ext e; simp [single_apply]
      by_cases e0 : e = 0
      · subst e0; simp [hm0, Ne.symm hm0, h2]; try ring
      by_cases em : e = -m
      · subst em; simp [hm0, Ne.symm hm0]
      · simp [Ne.symm e0, Ne.symm em, h4 e e0 em]
    · linear_combination h1 / 2
    · ring

/-- evaluation of a combination of `dform`s -/
lemma sum4_apply (g : Fin 4 → ℂ) (v : Fin 4 → (W →ₗ[ℂ] W)) (x : W) (t : Bool) (j : ℤ) :
    (∑ i, g i • v i) x (t, j) = g 0 * v 0 x (t, j) + g 1 * v 1 x (t, j) + g 2 * v 2 x (t, j) + g 3 * v 3 x (t, j) := by
  simp [Fin.sum_univ_four]

theorem vA_linInd (m : ℤ) (hm : 1 ≤ m) : LinearIndependent ℂ (vA m) := by
  have hm0 : m ≠ 0 := by omega
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm0
  refine Fintype.linearIndependent_iffₛ.mpr ?_
  intro f g hfg
  have ev : ∀ x t j, (∑ i, f i • vA m i) x (t, j) = (∑ i, g i • vA m i) x (t, j) := fun x t j => by rw [hfg]
  have e1 := ev (L 1) false 1
  have e2 := ev (L 0) false m
  have e3 := ev (L 0) true (-m)
  have e4 := ev (L 1) true 1
  have e5 := ev (L 2) true 2
  simp only [sum4_apply, vA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, dformL_false, dformL_true] at e1 e2 e3 e4 e5
  simp [single_apply, hm0, Ne.symm hm0] at e1 e2 e3 e4 e5
  have g0 : f 0 = g 0 := e1.resolve_right (by norm_num)
  have g1 : f 1 = g 1 := e2
  have g2 : f 2 = g 2 := e3
  have g3 : f 3 = g 3 := by
    rcases e4 with h | h
    · exact h
    rcases e5 with h' | h'
    · exact h'
    exact absurd (by linear_combination h' - 2 * h : (2:ℂ) = 0) (by norm_num)
  intro i; fin_cases i <;> assumption

/-- Example ex:circ-der (A): `Der(W(0,1), ∘_{L_m})` is `4`-dimensional. -/
theorem circ_der_A_dim (HD : HDerG 0 1) (m : ℤ) (hm : 1 ≤ m) :
    Module.finrank ℂ (derCircSub (L m)) = 4 := by
  rw [circ_der_A_span HD m hm, finrank_span_eq_card (vA_linInd m hm)]; simp

lemma sum3_apply (g : Fin 3 → ℂ) (v : Fin 3 → (W →ₗ[ℂ] W)) (x : W) (t : Bool) (j : ℤ) :
    (∑ i, g i • v i) x (t, j) = g 0 * v 0 x (t, j) + g 1 * v 1 x (t, j) + g 2 * v 2 x (t, j) := by
  simp [Fin.sum_univ_three]

lemma dform_add_apply (p k : ℤ →₀ ℂ) (ν c : ℂ) (x y : W) (q : ℂ) (t : Bool) (j : ℤ) :
    (dform p k ν c (x + q • y)) (t, j) = (dform p k ν c x) (t, j) + q * (dform p k ν c y) (t, j) := by
  simp

/-! ### Case (B): `w = L_m + I_0`, `m ≥ 1` -/

/-- Example ex:circ-der (B): the conditions. -/
theorem circ_der_B_cond (m : ℤ) (hm : 1 ≤ m) (p k : ℤ →₀ ℂ) (ν c : ℂ) :
    IsDerM 0 1 (circ 0 (L m + I 0)) (dform p k ν c) ↔
      (ν = 0 ∧ p 0 = 0 ∧ k 0 = p m - c * m ∧ (∀ e, e ≠ 0 → e ≠ m → p e = 0) ∧
        ∀ e, e ≠ 0 → e ≠ -m → k e = 0) := by
  have hm0 : m ≠ 0 := by omega
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm0
  have hw : L m + I 0 ≠ 0 := by
    intro h; have := congrArg (fun v : W => v (false, m)) h; simp [L, I] at this
  rw [dform_circ_iff _ _ _ _ _ hw, W_ext_iff]
  have ef : ∀ j, (dform p k ν c (L m + I 0)) (false, j) = ((j:ℂ) - 2 * m) * p (j - m) := fun j => by
    rw [map_add, Finsupp.add_apply, dformL_false, dformI_false, add_zero]
  have et : ∀ j, (dform p k ν c (L m + I 0)) (true, j) = (j:ℂ) * k (j - m) + (if j = m then c * (m:ℂ)^2 else 0) +
      (-(j:ℂ) * p j + (if j = 0 then ν else 0)) := fun j => by
    rw [map_add, Finsupp.add_apply, dformL_true, dformI_true, sub_zero]
  have rf : ∀ j, ((2 * ν) • (L m + I 0)) (false, j) = if j = m then 2 * ν else 0 := fun j => by
    rw [smul_add, Finsupp.add_apply, smulL_false, smulI_false, add_zero]
  have rt : ∀ j, ((2 * ν) • (L m + I 0)) (true, j) = if j = 0 then 2 * ν else 0 := fun j => by
    rw [smul_add, Finsupp.add_apply, smulL_true, smulI_true, zero_add]
  simp only [ef, et, rf, rt]
  constructor
  · rintro ⟨hf, ht⟩
    have hν : ν = 0 := by
      have := ht 0; rw [if_neg (by omega), if_pos rfl, if_pos rfl] at this; simp at this; linear_combination -this
    have hp0 : p 0 = 0 := by
      have := hf m; rw [if_pos rfl, sub_self] at this
      have h' : -(m:ℂ) * p 0 = 0 := by rw [hν] at this; linear_combination this
      exact (mul_eq_zero.1 h').resolve_left (neg_ne_zero.2 hmc)
    have hp : ∀ e, e ≠ 0 → e ≠ m → p e = 0 := by
      intro e he1 he2
      have := hf (e + m)
      rw [if_neg (by omega), show e + m - m = e by ring] at this
      push_cast at this
      exact (mul_eq_zero.1 this).resolve_left (by
        intro h; apply he2; exact_mod_cast (show (e:ℂ) = m by linear_combination h))
    refine ⟨hν, hp0, ?_, hp, fun e he1 he2 => ?_⟩
    · have := ht m; rw [if_pos rfl, if_neg hm0, if_neg hm0, sub_self] at this
      have h' : (m:ℂ) * (k 0 + c * m - p m) = 0 := by linear_combination this
      linear_combination (mul_eq_zero.1 h').resolve_left hmc
    · have := ht (e + m)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hp (e + m) (by omega) (by omega),
        show e + m - m = e by ring] at this
      have h' : ((e + m : ℤ) : ℂ) * k e = 0 := by linear_combination this
      exact (mul_eq_zero.1 h').resolve_left (by
        intro h; have := Int.cast_eq_zero.1 h; omega)
  · rintro ⟨hν, hp0, hk0, hp, hk⟩
    subst hν
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = m
      · subst hj; simp [hp0]
      · rw [if_neg hj]
        by_cases hj2 : j - m = m
        · have : (j:ℂ) = 2 * m := by exact_mod_cast (show j = 2 * m by omega)
          rw [this]; ring
        · rw [hp _ (by omega) hj2, mul_zero]
    · by_cases hj0 : j = 0
      · subst hj0; simp [Ne.symm hm0]
      by_cases hj : j = m
      · subst hj; rw [if_pos rfl, if_neg hj0, if_neg hj0, sub_self, hk0]; ring
      · rw [if_neg hj, if_neg hj0, if_neg hj0, hk _ (by omega) (by omega), hp j hj0 hj]; ring

noncomputable def vB (m : ℤ) : Fin 3 → (W →ₗ[ℂ] W) :=
  ![dform (single m 1) (single 0 1) 0 0, dform 0 (single (-m) 1) 0 0, dform 0 (single 0 (-(m:ℂ))) 0 1]

/-- they are `ad(L_m + I_0)`, `ad I_{-m}`, `E - m ad I_0` -/
theorem vB_eq (m : ℤ) : vB m 0 = br 0 1 (L m + I 0) ∧ vB m 1 = br 0 1 (I (-m)) ∧
    vB m 2 = Opow 0 2 - (m:ℂ) • br 0 1 (I 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, dform, witt_single', eta_single', map_zero,
      map_smul, map_add, zero_add, add_zero, zero_smul, one_smul] <;> module

theorem circ_der_B_span (HD : HDerG 0 1) (m : ℤ) (hm : 1 ≤ m) :
    derCircSub (L m + I 0) = Submodule.span ℂ (Set.range (vB m)) := by
  have hm0 : m ≠ 0 := by omega
  apply span_of_eq
  · intro i; fin_cases i
    · show IsDerM 0 1 (circ 0 (L m + I 0)) (dform (single m 1) (single 0 1) 0 0)
      rw [circ_der_B_cond m hm]
      refine ⟨rfl, by simp [single_apply, hm0], by simp, fun e h1 h2 => by simp [single_apply, Ne.symm h2],
        fun e h1 h2 => by simp [single_apply, Ne.symm h1]⟩
    · show IsDerM 0 1 (circ 0 (L m + I 0)) (dform 0 (single (-m) 1) 0 0)
      rw [circ_der_B_cond m hm]
      refine ⟨rfl, by simp, by simp [single_apply, hm0], fun e h1 h2 => by simp,
        fun e h1 h2 => by simp [single_apply, Ne.symm h2]⟩
    · show IsDerM 0 1 (circ 0 (L m + I 0)) (dform 0 (single 0 (-(m:ℂ))) 0 1)
      rw [circ_der_B_cond m hm]
      refine ⟨rfl, by simp, by simp, fun e h1 h2 => by simp, fun e h1 h2 => by simp [single_apply, Ne.symm h1]⟩
  · intro d hd
    obtain ⟨p, k, ν, c, rfl⟩ := der_form HD d hd.1
    obtain ⟨h1, h2, h3, h4, h5⟩ := (circ_der_B_cond m hm p k ν c).1 hd
    refine ⟨![p m, k (-m), c], ?_⟩
    simp only [Fin.sum_univ_three, vB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, dform_smul, dform_add]
    congr 1
    · ext e; simp [single_apply]
      by_cases e0 : e = 0
      · subst e0; simp [hm0, Ne.symm hm0, h2]
      by_cases em : e = m
      · subst em; simp [hm0, Ne.symm hm0]
      · simp [Ne.symm e0, Ne.symm em, h4 e e0 em]
    · ext e; simp [single_apply]
      by_cases e0 : e = 0
      · subst e0; simp [hm0, Ne.symm hm0, h3]; try ring
      by_cases em : e = -m
      · subst em; simp [hm0, Ne.symm hm0]
      · simp [Ne.symm e0, Ne.symm em, h5 e e0 em]
    · rw [h1]; ring
    · ring

theorem vB_linInd (m : ℤ) (hm : 1 ≤ m) : LinearIndependent ℂ (vB m) := by
  have hm0 : m ≠ 0 := by omega
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm0
  refine Fintype.linearIndependent_iffₛ.mpr ?_
  intro f g hfg
  have ev : ∀ x t j, (∑ i, f i • vB m i) x (t, j) = (∑ i, g i • vB m i) x (t, j) := fun x t j => by rw [hfg]
  have e1 := ev (L 0) false m
  have e2 := ev (L 0) true (-m)
  have e4 := ev (L 1) true 1
  have e5 := ev (L 2) true 2
  simp only [sum3_apply, vB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dformL_false, dformL_true] at e1 e2 e4 e5
  simp [single_apply, hm0, Ne.symm hm0] at e1 e2 e4 e5
  have g0 : f 0 = g 0 := by
    first | exact e1 | exact e1.symm | exact e1.resolve_right hmc | exact e1.resolve_left hmc
  have g1 : f 1 = g 1 := by
    first | exact e2 | exact e2.symm | exact e2.resolve_right hmc | exact e2.resolve_left hmc | exact e2.resolve_right (neg_ne_zero.2 hmc)
  have g2 : f 2 = g 2 := by
    rw [g0] at e4 e5
    have : (2:ℂ) * f 2 = 2 * g 2 := by linear_combination e5 - 2 * e4
    exact mul_left_cancel₀ (by norm_num) this
  intro i; fin_cases i <;> assumption

/-- Example ex:circ-der (B): `Der(W(0,1), ∘_{L_m+I_0})` is `3`-dimensional. -/
theorem circ_der_B_dim (HD : HDerG 0 1) (m : ℤ) (hm : 1 ≤ m) :
    Module.finrank ℂ (derCircSub (L m + I 0)) = 3 := by
  rw [circ_der_B_span HD m hm, finrank_span_eq_card (vB_linInd m hm)]; simp

/-! ### Case (C): `w = L_0 + qI_0` -/

/-- Example ex:circ-der (C): the conditions. -/
theorem circ_der_C_cond (q : ℂ) (p k : ℤ →₀ ℂ) (ν c : ℂ) :
    IsDerM 0 1 (circ 0 (L 0 + q • I 0)) (dform p k ν c) ↔
      (ν = 0 ∧ (∀ e, e ≠ 0 → p e = 0) ∧ ∀ e, e ≠ 0 → k e = 0) := by
  have hw : L 0 + q • I 0 ≠ 0 := by
    intro h; have := congrArg (fun v : W => v (false, 0)) h; simp [L, I] at this
  rw [dform_circ_iff _ _ _ _ _ hw, W_ext_iff]
  simp only [dform_add_apply, dformL_false, dformL_true, dformI_false, dformI_true, smul_add,
    Finsupp.add_apply, smulL_false, smulL_true, smul_smul, smulI_false, smulI_true, sub_zero,
    Int.cast_zero, mul_zero, sub_zero, zero_pow two_ne_zero]
  constructor
  · rintro ⟨hf, ht⟩
    have hν : ν = 0 := by have := hf 0; simp at this; first | exact this | exact this.symm
    refine ⟨hν, fun e he => ?_, fun e he => ?_⟩
    · have := hf e; rw [if_neg he] at this; simp at this
      exact this.resolve_left (by exact_mod_cast he)
    · have hp : p e = 0 := by
        have := hf e; rw [if_neg he] at this; simp at this
        exact this.resolve_left (by exact_mod_cast he)
      have := ht e; rw [if_neg he, if_neg he, if_neg he, hp] at this; simp at this
      exact this.resolve_left (by exact_mod_cast he)
  · rintro ⟨hν, hp, hk⟩
    subst hν
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = 0
      · subst hj; simp
      · rw [if_neg hj, hp j hj]; ring
    · by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, hp j hj, hk j hj]

noncomputable def vC : Fin 3 → (W →ₗ[ℂ] W) :=
  ![dform (single 0 1) 0 0 0, dform 0 (single 0 1) 0 0, dform 0 0 0 1]

/-- they are `ad L_0`, `ad I_0`, `E` -/
theorem vC_eq : vC 0 = br 0 1 (L 0) ∧ vC 1 = br 0 1 (I 0) ∧ vC 2 = Opow 0 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [vC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, dform, witt_single', eta_single', map_zero,
      map_smul, map_add, zero_add, add_zero, zero_smul, one_smul] <;> module

theorem circ_der_C_span (HD : HDerG 0 1) (q : ℂ) :
    derCircSub (L 0 + q • I 0) = Submodule.span ℂ (Set.range vC) := by
  apply span_of_eq
  · intro i; fin_cases i
    · show IsDerM 0 1 (circ 0 (L 0 + q • I 0)) (dform (single 0 1) 0 0 0)
      rw [circ_der_C_cond]
      exact ⟨rfl, fun e h => by simp [single_apply, Ne.symm h], fun e h => by simp⟩
    · show IsDerM 0 1 (circ 0 (L 0 + q • I 0)) (dform 0 (single 0 1) 0 0)
      rw [circ_der_C_cond]
      exact ⟨rfl, fun e h => by simp, fun e h => by simp [single_apply, Ne.symm h]⟩
    · show IsDerM 0 1 (circ 0 (L 0 + q • I 0)) (dform 0 0 0 1)
      rw [circ_der_C_cond]
      exact ⟨rfl, fun e h => by simp, fun e h => by simp⟩
  · intro d hd
    obtain ⟨p, k, ν, c, rfl⟩ := der_form HD d hd.1
    obtain ⟨h1, h2, h3⟩ := (circ_der_C_cond q p k ν c).1 hd
    refine ⟨![p 0, k 0, c], ?_⟩
    simp only [Fin.sum_univ_three, vC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, dform_smul, dform_add]
    congr 1
    · ext e; simp [single_apply]
      by_cases e0 : e = 0
      · subst e0; simp
      · simp [Ne.symm e0, h2 e e0]
    · ext e; simp [single_apply]
      by_cases e0 : e = 0
      · subst e0; simp
      · simp [Ne.symm e0, h3 e e0]
    · rw [h1]; ring
    · ring

theorem vC_linInd : LinearIndependent ℂ vC := by
  refine Fintype.linearIndependent_iffₛ.mpr ?_
  intro f g hfg
  have ev : ∀ x t j, (∑ i, f i • vC i) x (t, j) = (∑ i, g i • vC i) x (t, j) := fun x t j => by rw [hfg]
  have e1 := ev (L 1) false 1
  have e4 := ev (L 1) true 1
  have e5 := ev (L 2) true 2
  simp only [sum3_apply, vC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dformL_false, dformL_true] at e1 e4 e5
  simp [single_apply] at e1 e4 e5
  have g0 : f 0 = g 0 := e1.resolve_right (by norm_num)
  have g2 : f 2 = g 2 := by
    have : (2:ℂ) * f 2 = 2 * g 2 := by linear_combination e5 / 1 - 2 * e4
    exact mul_left_cancel₀ (by norm_num) this
  have g1 : f 1 = g 1 := by linear_combination e4 - g2
  intro i; fin_cases i <;> assumption

/-- Example ex:circ-der (C): `Der(W(0,1), ∘_{L_0+qI_0}) = span{ad L_0, ad I_0, E}`, `3`-dimensional. -/
theorem circ_der_C_dim (HD : HDerG 0 1) (q : ℂ) :
    Module.finrank ℂ (derCircSub (L 0 + q • I 0)) = 3 := by
  rw [circ_der_C_span HD q, finrank_span_eq_card vC_linInd]; simp

end Wab
