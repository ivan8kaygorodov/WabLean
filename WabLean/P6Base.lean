/-
  PART 6, §6 for arbitrary `b`: the operators `M(P)`, the space `V(P) = im M(P) + {O♭(P)}`,
  Lemma lem:separation (no prime is needed), Corollary cor:scalar.
-/
import WabLean.P5LieAut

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

/-- `M(P)k = PD_a(k) + bD_0(P)k`: the `I`-part of `[kη, P]` in `W(a,b)`. -/
noncomputable def MB (a b : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  (((br a b).compl₁₂ eta witt).compr₂ ipL).flip

lemma MB_apply (a b : ℂ) (P k : ℤ →₀ ℂ) (N : ℤ) : MB a b P k N = (br a b (eta k) (witt P)) (true, N) := by
  simp [MB, ipL, Finsupp.lcomapDomain, Finsupp.comapDomain_apply]

lemma br_eta_witt_MB (a b : ℂ) (P k : ℤ →₀ ℂ) : br a b (eta k) (witt P) = eta (MB a b P k) := by
  ext ⟨t, N⟩; rcases t with _ | _
  · rw [eta_apply_false, br_eta_witt_false]
  · rw [eta_apply_true, MB_apply]

lemma MB_single (a b : ℂ) (n : ℤ) (k : ℤ →₀ ℂ) (N : ℤ) :
    MB a b (single n 1) k N = ((((N - n : ℤ)) : ℂ) + a + b * n) * k (N - n) := by
  rw [MB_apply, show witt (single n 1) = L n by simp [L], br_eta_L_true]

lemma MB_single_single (a b : ℂ) (n j : ℤ) : MB a b (single n 1) (single j 1) = single (n + j) (((j:ℂ) + a + b * n)) := by
  ext N; rw [MB_single, single_apply, single_apply]
  by_cases h : j = N - n
  · subst h; rw [if_pos rfl, if_pos (by ring)]; ring
  · rw [if_neg h, if_neg (by omega), mul_zero]

/-! ### The space `𝒪` and `V(P)` -/

/-- `O ∈ 𝒪_{a,b}` (Theorem thm:LieDer): `𝒪 = 0` unless `a = A0 ∈ ℤ` and `b ∈ {0,1,2}`, where
`𝒪 = span{O₁,O₂}`, `ℂO₃`, `ℂO₄` respectively (`O_j(L_n) = n^{j-1} I_{n-a}`, `O_j(I) = 0`). -/
def IsO (a b : ℂ) (O : W →ₗ[ℂ] W) : Prop :=
  O = 0 ∨ ∃ A0 : ℤ, a = A0 ∧ ((b = 0 ∧ ∃ α β : ℂ, O = α • Opow A0 0 + β • Opow A0 1) ∨
    (b = 1 ∧ ∃ β : ℂ, O = β • Opow A0 2) ∨ (b = 2 ∧ ∃ β : ℂ, O = β • Opow A0 3))

lemma Opow_coef (A0 : ℤ) (e : ℕ) (P : ℤ →₀ ℂ) (M : ℤ) :
    (Opow A0 e (witt P)) (true, M) = (((M + A0 : ℤ)) : ℂ) ^ e * P (M + A0) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single n c =>
    simp [Opow, single_apply]
    by_cases h : n - A0 = M
    · have hn : n = M + A0 := by omega
      subst hn; rw [if_pos h, if_pos rfl]; push_cast; ring
    · rw [if_neg h, if_neg (by omega)]

lemma Opow_eta (A0 : ℤ) (e : ℕ) (Q : ℤ →₀ ℂ) : Opow A0 e (eta Q) = 0 := by
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single n c => simp [Opow]

lemma Opow_witt_I (A0 : ℤ) (e : ℕ) (P : ℤ →₀ ℂ) : wpL (Opow A0 e (witt P)) = 0 := by
  ext M; rw [wpL_apply]
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; simp
  | single n c => simp [Opow, single_apply]

/-- properties of `O ∈ 𝒪`: values in `I`, vanishing on `I`, support of `O♭(P)`, derivation. -/
lemma IsO_props (a b : ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) :
    (∀ Q, O (eta Q) = 0) ∧ (∀ x, wpL (O x) = 0) ∧ IsDer a b O ∧
      ∀ P M, ipL (O (witt P)) M ≠ 0 → ∃ A0 : ℤ, a = A0 ∧ P (M + A0) ≠ 0 ∧ (b = 1 → M + A0 ≠ 0) := by
  rcases hO with rfl | ⟨A0, rfl, hb⟩
  · refine ⟨fun Q => rfl, fun x => by simp, fun x y => by simp, fun P M h => by simp at h⟩
  have gen : ∀ (e : ℕ) (c : ℂ), (∀ Q, (c • Opow A0 e) (eta Q) = 0) ∧ (∀ x, wpL ((c • Opow A0 e) x) = 0) := by
    intro e c
    refine ⟨fun Q => by simp [Opow_eta], fun x => ?_⟩
    rw [decompL x, LinearMap.smul_apply, map_add, Opow_eta, add_zero, map_smul, Opow_witt_I, smul_zero]
  rcases hb with ⟨rfl, α, β, rfl⟩ | ⟨rfl, β, rfl⟩ | ⟨rfl, β, rfl⟩
  · refine ⟨fun Q => by simp [Opow_eta], fun x => ?_, ?_, fun P M h => ?_⟩
    · rw [LinearMap.add_apply, map_add, (gen 0 α).2, (gen 1 β).2, add_zero]
    · intro x y
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, der_O1 A0 x y, der_O2 A0 x y]
      rw [smul_add, smul_add]; abel
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Finsupp.add_apply,
        Finsupp.smul_apply, ipL_apply, Opow_coef, smul_eq_mul] at h
      refine ⟨A0, rfl, fun h0 => h (by rw [h0]; ring), fun h1 => by norm_num at h1⟩
  · refine ⟨(gen 2 β).1, (gen 2 β).2, ?_, fun P M h => ?_⟩
    · intro x y; simp only [LinearMap.smul_apply, map_smul, der_O3 A0 x y, smul_add]
    · simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, ipL_apply, Opow_coef, smul_eq_mul] at h
      refine ⟨A0, rfl, fun h0 => h (by rw [h0]; ring), fun _ h1 => h ?_⟩
      rw [show (((M + A0 : ℤ)) : ℂ) = 0 by exact_mod_cast h1]; ring
  · refine ⟨(gen 3 β).1, (gen 3 β).2, ?_, fun P M h => ?_⟩
    · intro x y; simp only [LinearMap.smul_apply, map_smul, der_O4 A0 x y, smul_add]
    · simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, ipL_apply, Opow_coef, smul_eq_mul] at h
      refine ⟨A0, rfl, fun h0 => h (by rw [h0]; ring), fun h1 => by norm_num at h1⟩

/-- `Y ∈ V(P) = im M(P) + {O♭(P) : O ∈ 𝒪}` -/
def InV (a b : ℂ) (P Y : ℤ →₀ ℂ) : Prop :=
  ∃ (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W), IsO a b O ∧ Y = MB a b P k + ipL (O (witt P))

/-! ### A lower bound for `‖b + l‖`, `l ∈ ℤ` -/

lemma exists_delta (b : ℂ) : ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℤ, b + l ≠ 0 → δ ≤ ‖b + l‖ := by
  by_cases hint : ∃ B0 : ℤ, b = B0
  · obtain ⟨B0, rfl⟩ := hint
    refine ⟨1, one_pos, fun l hl => ?_⟩
    rw [show (B0:ℂ) + l = ((B0 + l : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast]
    have : B0 + l ≠ 0 := by intro h; apply hl; rw [show (B0:ℂ) + l = ((B0 + l : ℤ) : ℂ) by push_cast; ring, h]; simp
    exact_mod_cast Int.one_le_abs this
  push Not at hint
  by_cases him : b.im = 0
  · set x := b.re
    have hx : Int.fract x ≠ 0 := by
      intro h; apply hint (⌊x⌋)
      apply Complex.ext <;> simp [him]
      have := Int.fract_add_floor x; rw [h, zero_add] at this; exact this.symm
    have hf0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
    have hf1 : Int.fract x < 1 := Int.fract_lt_one x
    refine ⟨min (Int.fract x) (1 - Int.fract x), lt_min hf0 (by linarith), fun l _ => ?_⟩
    have h1 : |x + l| ≤ ‖b + l‖ := by
      have := Complex.abs_re_le_norm (b + l); simpa [x] using this
    have hxl : x + l = (⌊x⌋ + l : ℤ) + Int.fract x := by push_cast; have := Int.floor_add_fract x; linarith
    rcases le_or_gt 0 (⌊x⌋ + l) with hm | hm
    · have : (0:ℝ) ≤ ((⌊x⌋ + l : ℤ) : ℝ) := by exact_mod_cast hm
      calc min (Int.fract x) (1 - Int.fract x) ≤ Int.fract x := min_le_left _ _
        _ ≤ |x + l| := by rw [hxl, abs_of_nonneg (by linarith)]; linarith
        _ ≤ _ := h1
    · have : ((⌊x⌋ + l : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show ⌊x⌋ + l ≤ -1 by omega)
      calc min (Int.fract x) (1 - Int.fract x) ≤ 1 - Int.fract x := min_le_right _ _
        _ ≤ |x + l| := by rw [hxl, abs_of_neg (by linarith)]; linarith
        _ ≤ _ := h1
  · refine ⟨|b.im|, abs_pos.2 him, fun l _ => ?_⟩
    have := Complex.abs_im_le_norm (b + l); simpa using this

/-- `A + (b+l)r ≠ 0` for all `l`, as soon as `‖A‖ < δr` (and `A ≠ 0`). -/
lemma ne_of_large (A b : ℂ) (r : ℤ) (δ : ℝ) (hδ : ∀ l : ℤ, b + l ≠ 0 → δ ≤ ‖b + l‖) (hr : 0 < r)
    (hA0 : A ≠ 0) (hAr : ‖A‖ < δ * r) : ∀ l : ℤ, A + (b + l) * r ≠ 0 := by
  intro l h
  by_cases hbl : b + l = 0
  · rw [hbl, zero_mul, add_zero] at h; exact hA0 h
  · have hA : A = -((b + l) * r) := by linear_combination h
    have : ‖A‖ = ‖b + l‖ * r := by
      rw [hA, norm_neg, norm_mul, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hr)]
    have := hδ l hbl
    have : (0:ℝ) < r := by exact_mod_cast hr
    nlinarith

/-! ### Lemma lem:separation, core -/

theorem sepCore (a b : ℂ) (S : Finset ℤ) (n r : ℤ) (hr : 0 < r)
    (hdiam : ∀ N ∈ S, ∀ M ∈ S, M ≠ N → ¬ r ∣ M - N)
    (hclass : ∀ A0 : ℤ, a = A0 → ∀ N ∈ S, ¬ r ∣ N - (n - A0))
    (hA : ∀ N ∈ S, (b ≠ 1 ∨ (N:ℂ) + a ≠ 0) → ∀ l : ℤ,
      (N:ℂ) + a + (b - 1) * n + l * r ≠ 0 ∧ (N:ℂ) + a + (b - 1) * n + (b + l) * r ≠ 0) :
    ∀ Y, Y.support ⊆ S → InV a b (single n 1 + single (n + r) 1) Y → Y = 0 := by
  intro Y hY ⟨k, O, hO, hk⟩
  obtain ⟨-, -, -, hOs⟩ := IsO_props a b O hO
  set P := single n (1:ℂ) + single (n + r) 1
  have ew : witt P = L n + L (n + r) := by simp [P, L]
  -- the `O`-part is supported in the class `n - a`
  have Ofl : ∀ M, ipL (O (witt P)) M ≠ 0 → ∃ A0 : ℤ, a = A0 ∧ r ∣ M - (n - A0) ∧ (b = 1 → M + A0 ≠ 0) := by
    intro M hM
    obtain ⟨A0, ha, hP, hb1⟩ := hOs P M hM
    refine ⟨A0, ha, ?_, hb1⟩
    simp only [P, Finsupp.add_apply, single_apply] at hP
    by_cases h1 : n = M + A0
    · rw [show M - (n - A0) = 0 by omega]; exact dvd_zero r
    · by_cases h2 : n + r = M + A0
      · exact ⟨1, by omega⟩
      · rw [if_neg h1, if_neg h2, add_zero] at hP; exact absurd rfl hP
  ext N
  by_cases hN : N ∈ S
  swap
  · simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra h; exact hN (hY (by simpa using h))
  have hMBN : ∀ M, MB a b P k M = (((M - n : ℤ) : ℂ) + a + b * n) * k (M - n) +
      (((M - (n + r) : ℤ) : ℂ) + a + b * ((n + r : ℤ) : ℂ)) * k (M - (n + r)) := by
    intro M; rw [MB_apply, ew, map_add, Finsupp.add_apply, br_eta_L_true, br_eta_L_true]
  by_cases hex : b = 1 ∧ (N:ℂ) + a = 0
  · -- `Y_{-a} = 0` for `b = 1`
    obtain ⟨hb1, hNa⟩ := hex
    have := congrArg (fun w : ℤ →₀ ℂ => w N) hk
    simp only [Finsupp.add_apply, hMBN] at this
    rw [this, hb1]
    have hO0 : ipL (O (witt P)) N = 0 := by
      by_contra hc
      obtain ⟨A0, ha, -, hb⟩ := Ofl N hc
      apply hb hb1; subst ha; exact_mod_cast (show ((N + A0 : ℤ) : ℂ) = 0 by push_cast; exact hNa)
    rw [hO0]; simp only [Finsupp.coe_zero, Pi.zero_apply]; push_cast
    linear_combination (k (N - n) + k (N - (n + r))) * hNa
  have hcond : b ≠ 1 ∨ (N:ℂ) + a ≠ 0 := by
    by_contra hc; push Not at hc; exact hex hc
  set j := N - n
  set k' : ℤ →₀ ℂ := k.filter (fun i => r ∣ i - j)
  have hk' : br a b (eta k') (L n + L (n + r)) = Y N • I (n + j) + (0:ℂ) • I (n + r + j) := by
    ext ⟨t, M⟩
    rcases t with _ | _
    · simp [br_eta_L_false, I]
    · simp only [map_add, Finsupp.add_apply, br_eta_L_true, I, Finsupp.smul_apply, single_apply,
        smul_eq_mul, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero, zero_mul, ite_self, add_zero]
      by_cases hdiv : r ∣ M - N
      · have f1 : k' (M - n) = k (M - n) := by
          simp only [k', Finsupp.filter_apply]; rw [if_pos]; simp only [j]
          rw [show M - n - (N - n) = M - N by ring]; exact hdiv
        have f2 : k' (M - (n + r)) = k (M - (n + r)) := by
          simp only [k', Finsupp.filter_apply]; rw [if_pos]; simp only [j]
          rw [show M - (n + r) - (N - n) = M - N - r by ring]; exact dvd_sub hdiv dvd_rfl
        rw [f1, f2, ← hMBN]
        have hYM := congrArg (fun w : ℤ →₀ ℂ => w M) hk
        simp only [Finsupp.add_apply] at hYM
        have hO0 : ipL (O (witt P)) M = 0 := by
          by_contra hc
          obtain ⟨A0, ha, hdv, -⟩ := Ofl M hc
          apply hclass A0 ha N hN
          have := dvd_sub hdv hdiv
          rw [show M - (n - A0) - (M - N) = N - (n - A0) by ring] at this; exact this
        rw [hO0, add_zero] at hYM
        rw [← hYM]
        by_cases hMN : M = N
        · subst hMN; simp [j]
        · rw [if_neg (by simp only [j]; omega)]
          by_contra hYM'
          exact hdiam N hN M (hY (by simpa using hYM')) hMN hdiv
      · have f1 : k' (M - n) = 0 := by
          simp only [k', Finsupp.filter_apply]; rw [if_neg]; simp only [j]
          rw [show M - n - (N - n) = M - N by ring]; exact hdiv
        have f2 : k' (M - (n + r)) = 0 := by
          simp only [k', Finsupp.filter_apply]; rw [if_neg]; simp only [j]
          rw [show M - (n + r) - (N - n) = M - N - r by ring]
          intro h'; exact hdiv (by have := dvd_add h' (dvd_refl r); simpa using this)
        rw [f1, f2]; simp only [mul_zero, add_zero]
        rw [if_neg]; simp only [j]; intro h'; apply hdiv; rw [show M - N = 0 by omega]; exact dvd_zero r
  have tp := (lem_twopoint a b j n (n + r) (by omega) (Y N) 0 k' hk').2
  simp only at tp
  have hAN := hA N hN hcond
  have := tp (by
      intro l _ _; have := (hAN l).1; simp only [j] at this ⊢; push_cast
      intro h'; apply this; linear_combination h')
    (by
      intro l _; have := (hAN l).2; simp only [j] at this ⊢; push_cast
      intro h'; apply this; linear_combination h')
  simp only [zero_mul] at this
  have hc' : (j:ℂ) + a + b * ((n + r : ℤ) : ℂ) + (0:ℤ) * ((n + r - n : ℤ) : ℂ) ≠ 0 := by
    have := (hAN 0).2; simp only [j] at this ⊢; push_cast; intro h'; apply this; linear_combination h'
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 this).resolve_right hc'

end Wab
