/-
  PART 5, §2: Theorem thm:LieQAut, necessity, assembled — cases `b = 0` (twists (T2)) and
  `b = 1` (twists (T3)), for `a ∉ ℤ` and for `a ∈ ℤ` (with the maps `Φ`, `Φ'`).
-/
import WabLean.P5Step3c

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

/-- a linear map vanishing on all `I_m` and with zero Witt parts on all `L_n` -/
lemma lin_zero (T : W →ₗ[ℂ] W) (hL : ∀ n, wpL (T (L n)) = 0) (hI : ∀ m, T (I m) = 0) :
    (∀ x, wpL (T x) = 0) ∧ ∀ Q, T (eta Q) = 0 := by
  have hx : ∀ x, wpL (T x) = 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | single i c =>
      obtain ⟨_|_, n⟩ := i
      · rw [show single (false, n) c = c • L n by simp [L], map_smul, map_smul, hL, smul_zero]
      · rw [show single (true, n) c = c • I n by simp [I], map_smul, hI, smul_zero, map_zero]
  refine ⟨hx, fun Q => ?_⟩
  rw [eta_sum, map_sum]; apply Finset.sum_eq_zero; intro j _; rw [map_smul, hI, smul_zero]

lemma wpL_single_true (j : ℤ) (c : ℂ) : wpL (single (true, j) c) = 0 := by
  rw [show single (true, j) c = eta (single j c) by simp, wpL_eta]
lemma wpL_single_false (j : ℤ) (c : ℂ) : wpL (single (false, j) c) = single j c := by
  rw [show single (false, j) c = witt (single j c) by simp, wpL_witt]

/-- assembly of steps (2)–(4) for a pair of monomial twists -/
theorem assemble (a b : ℂ) (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br a b x y) = br a b (F x) (F y))
    (cL dI cL' dI' : ℤ → ℂ) (ε k e : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h1 : ∀ n, cL n ≠ 0) (h2 : ∀ m, dI m ≠ 0) (h3 : ∀ n, cL' n ≠ 0) (h4 : ∀ m, dI' m ≠ 0)
    (hLL : ∀ n m : ℤ, ((n:ℂ) - m) * cL' (n + m) = cL n * cL m * ((ε:ℂ) * ((n:ℂ) - m)))
    (hLI : ∀ n m : ℤ, (-((m:ℂ) + a + b * n)) * dI' (n + m) =
      cL n * dI m * (-((((ε * m + e : ℤ)) : ℂ) + a + b * (((ε * n + k : ℤ)) : ℂ))))
    (Φ Φ' : W →ₗ[ℂ] W) (hΦ : ∀ x y, br a b (Φ x) y = 0) (hΦ' : ∀ x y, Φ' (br a b x y) = 0)
    (hTL : ∀ n, wpL (F (L n) - Φ (L n)) = single (ε * n + k) (cL n))
    (hTI : ∀ m, F (I m) - Φ (I m) = single (true, ε * m + e) (dI m))
    (hTL' : ∀ n, wpL (A (L n) - Φ' (L n)) = single (ε * n + 2 * k) (cL' n))
    (hTI' : ∀ m, A (I m) - Φ' (I m) = single (true, ε * m + (k + e)) (dI' m)) :
    ∃ N N' : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧
      (∀ x, wpL (N' x) = 0) ∧ (∀ Q, N' (eta Q) = 0) ∧ IsQDer a b N' N ∧
      (∀ x, F x = Mon cL dI ε k e x + N (Mon cL dI ε k e x) + Φ x) ∧
      (∀ x, A x = Mon cL' dI' ε (2 * k) (k + e) x + N' (Mon cL' dI' ε (2 * k) (k + e) x) + Φ' x) := by
  have hb := Mon_bij cL dI ε k e hε h1 h2
  have hb' := Mon_bij cL' dI' ε (2 * k) (k + e) hε h3 h4
  set Θ := LinearEquiv.ofBijective _ hb with hΘd
  set Θ' := LinearEquiv.ofBijective _ hb' with hΘd'
  have hΘ : ∀ x y, Θ' (br a b x y) = br a b (Θ x) (Θ y) := by
    have := Mon_qaut a b cL dI cL' dI' ε k e hLL hLI
    intro x y; exact this x y
  obtain ⟨zF, zFI⟩ := lin_zero (F.toLinearMap - Φ - Θ.toLinearMap)
    (fun n => by simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub] at hTL ⊢
                 rw [hTL, hΘd, LinearEquiv.ofBijective_apply, Mon_L, wpL_single_false, sub_self])
    (fun m => by simp only [LinearMap.sub_apply, LinearEquiv.coe_coe]
                 rw [hTI, hΘd, LinearEquiv.ofBijective_apply, Mon_I, sub_self])
  obtain ⟨zA, zAI⟩ := lin_zero (A.toLinearMap - Φ' - Θ'.toLinearMap)
    (fun n => by simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub] at hTL' ⊢
                 rw [hTL', hΘd', LinearEquiv.ofBijective_apply, Mon_L, wpL_single_false, sub_self])
    (fun m => by simp only [LinearMap.sub_apply, LinearEquiv.coe_coe]
                 rw [hTI', hΘd', LinearEquiv.ofBijective_apply, Mon_I, sub_self])
  obtain ⟨N, N', p1, p2, p3, p4, hq, hF, hA⟩ := unipotent a b A F h Θ Θ' hΘ
    (Mon_symm_eta _ _ _ _ _ hb) (Mon_symm_eta _ _ _ _ _ hb') Φ Φ' hΦ hΦ'
    (fun x => by simpa using zF x) (fun Q => by simpa using zFI Q)
    (fun x => by simpa using zA x) (fun Q => by simpa using zAI Q)
  refine ⟨N, N', p1, p2, p3, p4, hq, fun x => ?_, fun x => ?_⟩
  · have := hF x; simp only [LinearEquiv.coe_coe] at this; rw [this]; simp [Θ]
  · have := hA x; simp only [LinearEquiv.coe_coe] at this; rw [this]; simp [Θ']

/-- the conditions `hLL` for the Witt components `λεγ^n`, `λ²εγ^n` -/
lemma hLL_std (lam γ : ℂ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (n m : ℤ) :
    ((n:ℂ) - m) * (lam ^ 2 * ε * γ ^ (n + m)) = lam * ε * γ ^ n * (lam * ε * γ ^ m) * ((ε:ℂ) * ((n:ℂ) - m)) := by
  have hεC : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [zpow_add₀ hγ]; linear_combination (-(lam ^ 2 * γ ^ n * γ ^ m * ((n:ℂ) - m) * ε)) * hεC

/-! ### Case `b = 0`, `a ∉ ℤ`: twist (T2) -/

/-- Theorem thm:LieQAut, necessity, `b = 0`, `a ∉ ℤ`: `F = (id+N)Θ`, `𝖠 = (id+N')Θ'` with
`(Θ',Θ)` of type (T2) and `(N',N) ∈ 𝒰`. -/
theorem lieQAut_nec_T2 (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (HQ : HQDerG a 0) (HW : HWittQDer)
    (HAW : HAutWitt) (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br a 0 x y) = br a 0 (F x) (F y)) :
    ∃ (lam γ μ : ℂ) (k e ε : ℤ), lam ≠ 0 ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      ∃ N N' : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧
        (∀ x, wpL (N' x) = 0) ∧ (∀ Q, N' (eta Q) = 0) ∧ IsQDer a 0 N' N ∧
        (∀ x, F x = T2 a lam γ μ ε k e (fun m => 1 / (((ε * m + e : ℤ) : ℂ) + a)) x +
          N (T2 a lam γ μ ε k e (fun m => 1 / (((ε * m + e : ℤ) : ℂ) + a)) x)) ∧
        (∀ x, A x = T2' lam γ μ ε k e x + N' (T2' lam γ μ ε k e x)) := by
  obtain ⟨lam, γ, k, ε, hl, hγ, hε, hw⟩ := witt_part a 0 HQ HW HAW A F h
  obtain ⟨μ, e, hμ, hAI, hFc⟩ := step3_T2 a HQ A F h lam γ k ε hl hγ hε (fun n => (hw n).1)
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set g : ℤ → ℂ := fun m => 1 / (((ε * m + e : ℤ) : ℂ) + a)
  have hg : ∀ m, g m * (((ε * m + e : ℤ) : ℂ) + a) = 1 := fun m => by simp only [g]; exact one_div_mul_cancel (ha _)
  have hFI : ∀ m, F (I m) = single (true, ε * m + e) (((m:ℂ) + a) * g m * μ * γ ^ m) := by
    intro m
    ext ⟨t, j⟩; rcases t with _ | _
    · have := congrArg (fun z : ℤ →₀ ℂ => z j) (F_I a 0 HQ A F h m)
      simp only [wpL_apply, Finsupp.coe_zero, Pi.zero_apply] at this; rw [this]; simp
    · have c := hFc m j
      apply mul_left_cancel₀ (ha j)
      rw [c, single_apply]
      by_cases hj : j = ε * m + e
      · subst hj; rw [if_pos rfl, if_pos rfl]
        have := hg m; linear_combination (-(((m:ℂ) + a) * μ * γ ^ m)) * this
      · rw [if_neg hj, if_neg (by intro h0; injection h0 with _ h0; exact hj h0.symm), mul_zero]
  obtain ⟨N, N', p1, p2, p3, p4, hq, hF, hA⟩ := assemble a 0 A F h
    (fun n => lam * ε * γ ^ n) (fun m => ((m:ℂ) + a) * g m * μ * γ ^ m)
    (fun n => lam ^ 2 * ε * γ ^ n) (fun m => lam * ε * μ * γ ^ m) ε k e hε
    (fun n => mul_ne_zero (mul_ne_zero hl hεne) (zpow_ne_zero _ hγ))
    (fun m => mul_ne_zero (mul_ne_zero (mul_ne_zero (ha m) (by intro h0; have := hg m; rw [h0, zero_mul] at this; exact zero_ne_one this)) hμ) (zpow_ne_zero _ hγ))
    (fun n => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl) hεne) (zpow_ne_zero _ hγ))
    (fun m => mul_ne_zero (mul_ne_zero (mul_ne_zero hl hεne) hμ) (zpow_ne_zero _ hγ))
    (hLL_std lam γ ε hε hγ)
    (fun n m => by
      simp only [zero_mul, add_zero]; rw [zpow_add₀ hγ]
      have := hg m
      linear_combination (lam * ε * μ * γ ^ n * γ ^ m * ((m:ℂ) + a)) * this)
    0 0 (by simp) (by simp)
    (fun n => by simp [(hw n).1]) (fun m => by simp [hFI m])
    (fun n => by simp [(hw n).2]) (fun m => by simp [hAI m])
  refine ⟨lam, γ, μ, k, e, ε, hl, hγ, hμ, hε, N, N', p1, p2, p3, p4, hq, fun x => ?_, fun x => ?_⟩
  · rw [hF x]
    have : T2 a lam γ μ ε k e g = Mon (fun n => lam * ε * γ ^ n) (fun m => ((m:ℂ) + a) * g m * μ * γ ^ m) ε k e := by
      apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [T2, Mon]
    rw [this]; simp
  · rw [hA x]
    have : T2' lam γ μ ε k e = Mon (fun n => lam ^ 2 * ε * γ ^ n) (fun m => lam * ε * μ * γ ^ m) ε (2 * k) (k + e) := by
      apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [T2', Mon, add_assoc]
    rw [this]; simp

/-! ### Case `b = 0`, `a = A0 ∈ ℤ`: twist (T2) with `e = s`, and `Φ : W → ℂI_{-a}` -/

/-- Theorem thm:LieQAut, necessity, `b = 0`, `a ∈ ℤ`: `F = (id+N)Θ + Φ`, `𝖠 = (id+N')Θ'` with
`Θ(L_n) = λεγ^nL_{εn+k}`, `Θ(I_m) = εμγ^mI_{εm+s}`, `Θ'(I_m) = λεμγ^mI_{εm+k+s}` (`s = εa - a`),
`Φ(x) = φ(x) I_{-a}` for a linear functional `φ`, and `(N',N) ∈ 𝒰`. -/
theorem lieQAut_nec_T2Z (A0 : ℤ) (HQ : HQDerG (A0:ℂ) 0) (HW : HWittQDer) (HAW : HAutWitt)
    (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br (A0:ℂ) 0 x y) = br (A0:ℂ) 0 (F x) (F y)) :
    ∃ (lam γ μ : ℂ) (k ε : ℤ), lam ≠ 0 ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      ∃ (φ : W →ₗ[ℂ] ℂ) (N N' : W →ₗ[ℂ] W), (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧
        (∀ x, wpL (N' x) = 0) ∧ (∀ Q, N' (eta Q) = 0) ∧ IsQDer (A0:ℂ) 0 N' N ∧
        (∀ x, F x = Mon (fun n => lam * ε * γ ^ n) (fun m => ε * μ * γ ^ m) ε k (ε * A0 - A0) x +
          N (Mon (fun n => lam * ε * γ ^ n) (fun m => ε * μ * γ ^ m) ε k (ε * A0 - A0) x) + φ x • I (-A0)) ∧
        (∀ x, A x = Mon (fun n => lam ^ 2 * ε * γ ^ n) (fun m => lam * ε * μ * γ ^ m) ε (2 * k) (k + (ε * A0 - A0)) x +
          N' (Mon (fun n => lam ^ 2 * ε * γ ^ n) (fun m => lam * ε * μ * γ ^ m) ε (2 * k) (k + (ε * A0 - A0)) x)) := by
  obtain ⟨lam, γ, k, ε, hl, hγ, hε, hw⟩ := witt_part (A0:ℂ) 0 HQ HW HAW A F h
  obtain ⟨μ, e, hμ, hAI, hFc⟩ := step3_T2 (A0:ℂ) HQ A F h lam γ k ε hl hγ hε (fun n => (hw n).1)
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have cast_ne : ∀ z : ℤ, z ≠ 0 → (z:ℂ) ≠ 0 := fun z hz => by exact_mod_cast hz
  -- `e = s`
  have hes : e = ε * A0 - A0 := by
    set ms := ε * (-A0 - e)
    have hms : ms = -A0 := by
      by_contra hne
      have c := hFc ms (ε * ms + e)
      have hj : ε * ms + e = -A0 := by simp only [ms]; rcases hε with rfl | rfl <;> ring
      rw [if_pos rfl, hj] at c
      push_cast at c
      have h1 : ((ms:ℂ) + A0) ≠ 0 := by
        have := cast_ne (ms + A0) (by omega); push_cast at this; exact this
      exact mul_ne_zero (mul_ne_zero h1 hμ) (zpow_ne_zero _ hγ) (by linear_combination -c)
    simp only [ms] at hms; rcases hε with rfl | rfl <;> omega
  subst hes
  set s := ε * A0 - A0
  set cL : ℤ → ℂ := fun n => lam * ε * γ ^ n
  set dI : ℤ → ℂ := fun m => ε * μ * γ ^ m
  -- `F(I_m) - Θ(I_m) ∈ ℂ I_{-a}`
  have hdiff : ∀ m (t : Bool) (j : ℤ), (t, j) ≠ (true, -A0) →
      (F (I m) - Mon cL dI ε k s (I m)) (t, j) = 0 := by
    intro m t j htj
    rw [Mon_I, Finsupp.sub_apply]
    rcases t with _ | _
    · have := congrArg (fun z : ℤ →₀ ℂ => z j) (F_I (A0:ℂ) 0 HQ A F h m)
      simp only [wpL_apply, Finsupp.coe_zero, Pi.zero_apply] at this; rw [this]; simp
    · have hj : j ≠ -A0 := fun h0 => htj (by rw [h0])
      have hjA : (j:ℂ) + A0 ≠ 0 := by
        have := cast_ne (j + A0) (by omega); push_cast at this; exact this
      have c := hFc m j
      rw [single_apply]
      by_cases hjm : j = ε * m + s
      · rw [if_pos (by rw [hjm])]
        rw [if_pos hjm] at c
        have hmA : (m:ℂ) + A0 ≠ 0 := by
          intro h0; apply hj; rw [hjm]
          have : m = -A0 := by exact_mod_cast (show (m:ℂ) = ((-A0 : ℤ) : ℂ) by push_cast; linear_combination h0)
          subst this; simp only [s]; ring
        apply mul_left_cancel₀ hjA
        rw [mul_sub, c, hjm]; simp only [dI, s]; push_cast
        linear_combination (-((m:ℂ) + A0) * μ * γ ^ m) * hεC
      · rw [if_neg (by intro h0; injection h0 with _ h0; exact hjm h0.symm), sub_zero]
        rw [if_neg hjm] at c
        exact (mul_eq_zero.1 c).resolve_left hjA
  set φ : W →ₗ[ℂ] ℂ := Finsupp.lapply (true, -A0) ∘ₗ (F.toLinearMap - Mon cL dI ε k s) ∘ₗ DI
  set Φ : W →ₗ[ℂ] W := φ.smulRight (I (-A0))
  have hΦI : ∀ m, F (I m) - Φ (I m) = single (true, ε * m + s) (dI m) := by
    intro m
    have hDI : DI (I m) = I m := by simp [I]
    rw [← Mon_I cL dI ε k s m, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
    ext ⟨t, j⟩
    by_cases htj : (t, j) = (true, -A0)
    · rw [htj]; simp [Φ, φ, hDI, I]
    · rw [hdiff m t j htj]
      simp only [Φ, φ, LinearMap.smulRight_apply, LinearMap.comp_apply, hDI, Finsupp.smul_apply, I,
        smul_eq_mul]
      rw [single_apply, if_neg (Ne.symm htj), mul_zero]
  obtain ⟨N, N', p1, p2, p3, p4, hq, hF, hA⟩ := assemble (A0:ℂ) 0 A F h cL dI
    (fun n => lam ^ 2 * ε * γ ^ n) (fun m => lam * ε * μ * γ ^ m) ε k s hε
    (fun n => mul_ne_zero (mul_ne_zero hl hεne) (zpow_ne_zero _ hγ))
    (fun m => mul_ne_zero (mul_ne_zero hεne hμ) (zpow_ne_zero _ hγ))
    (fun n => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl) hεne) (zpow_ne_zero _ hγ))
    (fun m => mul_ne_zero (mul_ne_zero (mul_ne_zero hl hεne) hμ) (zpow_ne_zero _ hγ))
    (hLL_std lam γ ε hε hγ)
    (fun n m => by
      simp only [cL, dI, s, zero_mul, add_zero]; rw [zpow_add₀ hγ]; push_cast
      linear_combination ((lam * μ * γ ^ n * γ ^ m) * ((m:ℂ) + A0) * ε) * hεC)
    Φ 0 (fun x y => by simp [Φ, central_I]) (by simp)
    (fun n => by have hDIL : DI (L n) = 0 := by simp [L]
                 simp [Φ, φ, hDIL, (hw n).1, cL]) hΦI
    (fun n => by simp [(hw n).2]) (fun m => by simp [hAI m, s, add_assoc])
  refine ⟨lam, γ, μ, k, ε, hl, hγ, hμ, hε, φ, N, N', p1, p2, p3, p4, hq, fun x => ?_, fun x => ?_⟩
  · rw [hF x]; simp only [Φ, LinearMap.smulRight_apply]; rfl
  · rw [hA x]; simp only [LinearMap.zero_apply, add_zero]; rfl

/-! ### Case `b = 1`, `a ∉ ℤ`: twist (T3) -/

/-- Theorem thm:LieQAut, necessity, `b = 1`, `a ∉ ℤ`: `F = (id+N)Θ`, `𝖠 = (id+N')Θ'` with
`(Θ',Θ)` of type (T3) and `(N',N) ∈ 𝒰`. -/
theorem lieQAut_nec_T3 (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (HQ : HQDerG a 1) (HW : HWittQDer)
    (HAW : HAutWitt) (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br a 1 x y) = br a 1 (F x) (F y)) :
    ∃ (lam γ μ : ℂ) (k e ε : ℤ), lam ≠ 0 ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      ∃ N N' : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧
        (∀ x, wpL (N' x) = 0) ∧ (∀ Q, N' (eta Q) = 0) ∧ IsQDer a 1 N' N ∧
        (∀ x, F x = T3 γ μ lam ε k e x + N (T3 γ μ lam ε k e x)) ∧
        (∀ x, A x = T3' a lam γ μ ε k e (fun m => 1 / ((m:ℂ) + a)) x +
          N' (T3' a lam γ μ ε k e (fun m => 1 / ((m:ℂ) + a)) x)) := by
  obtain ⟨lam, γ, k, ε, hl, hγ, hε, hw⟩ := witt_part a 1 HQ HW HAW A F h
  obtain ⟨μ, e, hμ, hFI, hAc, hAw⟩ := step3_T3 a HQ A F h lam γ k ε hl hγ hε (fun n => (hw n).1)
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set g : ℤ → ℂ := fun m => 1 / ((m:ℂ) + a)
  have hg : ∀ m, g m * ((m:ℂ) + a) = 1 := fun m => by simp only [g]; exact one_div_mul_cancel (ha _)
  set dI' : ℤ → ℂ := fun m => (((ε * m + e + k : ℤ) : ℂ) + a) * g m * (lam * ε * μ * γ ^ m)
  have hAI : ∀ m, A (I m) = single (true, ε * m + (k + e)) (dI' m) := by
    intro m
    ext ⟨t, M⟩; rcases t with _ | _
    · have := congrArg (fun z : ℤ →₀ ℂ => z M) (hAw m (ha m))
      simp only [wpL_apply, Finsupp.coe_zero, Pi.zero_apply] at this; rw [this]; simp
    · apply mul_left_cancel₀ (ha m)
      rw [hAc m M, single_apply]
      by_cases hM : M = ε * m + (k + e)
      · rw [if_pos hM, if_pos (by rw [hM])]
        simp only [dI']; have := hg m
        linear_combination (-(lam * ε * μ * γ ^ m * (((ε * m + e + k : ℤ) : ℂ) + a))) * this
      · rw [if_neg hM, if_neg (by intro h0; injection h0 with _ h0; exact hM h0.symm), mul_zero]
  obtain ⟨N, N', p1, p2, p3, p4, hq, hF, hA⟩ := assemble a 1 A F h
    (fun n => lam * ε * γ ^ n) (fun m => μ * γ ^ m) (fun n => lam ^ 2 * ε * γ ^ n) dI' ε k e hε
    (fun n => mul_ne_zero (mul_ne_zero hl hεne) (zpow_ne_zero _ hγ))
    (fun m => mul_ne_zero hμ (zpow_ne_zero _ hγ))
    (fun n => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl) hεne) (zpow_ne_zero _ hγ))
    (fun m => mul_ne_zero (mul_ne_zero (ha _) (by intro h0; have := hg m; rw [h0, zero_mul] at this; exact zero_ne_one this))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hl hεne) hμ) (zpow_ne_zero _ hγ)))
    (hLL_std lam γ ε hε hγ)
    (fun n m => by
      simp only [dI', one_mul]; rw [zpow_add₀ hγ]
      have := hg (n + m); push_cast at this ⊢
      linear_combination (-(lam * ε * μ * γ ^ n * γ ^ m) * ((ε:ℂ) * (n + m) + e + k + a)) * this)
    0 0 (by simp) (by simp)
    (fun n => by simp [(hw n).1]) (fun m => by simp [hFI m])
    (fun n => by simp [(hw n).2]) (fun m => by simp [hAI m])
  refine ⟨lam, γ, μ, k, e, ε, hl, hγ, hμ, hε, N, N', p1, p2, p3, p4, hq, fun x => ?_, fun x => ?_⟩
  · rw [hF x]
    have : T3 γ μ lam ε k e = Mon (fun n => lam * ε * γ ^ n) (fun m => μ * γ ^ m) ε k e := by
      apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [T3, Mon]
    rw [this]; simp
  · rw [hA x]
    have : T3' a lam γ μ ε k e g = Mon (fun n => lam ^ 2 * ε * γ ^ n) dI' ε (2 * k) (k + e) := by
      apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [T3', Mon, dI', add_assoc] <;> ring_nf
    rw [this]; simp

/-! ### Case `b = 1`, `a = A0 ∈ ℤ`: twist (T3) with `k + e = s`, and `Φ' = ε_a(·) u` -/

/-- Theorem thm:LieQAut, necessity, `b = 1`, `a ∈ ℤ`: `F = (id+N)Θ`, `𝖠 = (id+N')Θ' + Φ'` with
`Θ(I_m) = μγ^mI_{εm+e}`, `Θ'(I_m) = λμγ^mI_{εm+s}` (`k + e = s = εa - a`),
`Φ'(x) = ε_a(x) u`, and `(N',N) ∈ 𝒰`. -/
theorem lieQAut_nec_T3Z (A0 : ℤ) (HQ : HQDerG (A0:ℂ) 1) (HW : HWittQDer) (HAW : HAutWitt)
    (A F : W ≃ₗ[ℂ] W) (h : ∀ x y, A (br (A0:ℂ) 1 x y) = br (A0:ℂ) 1 (F x) (F y)) :
    ∃ (lam γ μ : ℂ) (k e ε : ℤ), lam ≠ 0 ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ k + e = ε * A0 - A0 ∧
      ∃ (u : W) (N N' : W →ₗ[ℂ] W), (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧
        (∀ x, wpL (N' x) = 0) ∧ (∀ Q, N' (eta Q) = 0) ∧ IsQDer (A0:ℂ) 1 N' N ∧
        (∀ x, F x = Mon (fun n => lam * ε * γ ^ n) (fun m => μ * γ ^ m) ε k e x +
          N (Mon (fun n => lam * ε * γ ^ n) (fun m => μ * γ ^ m) ε k e x)) ∧
        (∀ x, A x = Mon (fun n => lam ^ 2 * ε * γ ^ n) (fun m => lam * μ * γ ^ m) ε (2 * k) (k + e) x +
          N' (Mon (fun n => lam ^ 2 * ε * γ ^ n) (fun m => lam * μ * γ ^ m) ε (2 * k) (k + e) x) +
          epsA A0 x • u) := by
  obtain ⟨lam, γ, k, ε, hl, hγ, hε, hw⟩ := witt_part (A0:ℂ) 1 HQ HW HAW A F h
  obtain ⟨μ, e, hμ, hFI, hAc, hAw⟩ := step3_T3 (A0:ℂ) HQ A F h lam γ k ε hl hγ hε (fun n => (hw n).1)
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- `k + e = s`
  have hke : k + e = ε * A0 - A0 := by
    have c := hAc (-A0) (ε * (-A0) + (k + e))
    rw [if_pos rfl] at c; push_cast at c
    have : (lam * ε * μ * γ ^ (-A0)) * (((ε * (-A0) + e + k : ℤ) : ℂ) + A0) = 0 := by
      push_cast; linear_combination -c
    have h2 := (mul_eq_zero.1 this).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hl hεne) hμ) (zpow_ne_zero _ hγ))
    have : ε * (-A0) + e + k + A0 = 0 := by exact_mod_cast (show (((ε * (-A0) + e + k + A0 : ℤ)) : ℂ) = 0 by push_cast at h2 ⊢; exact h2)
    linarith
  set dI' : ℤ → ℂ := fun m => lam * μ * γ ^ m
  set Θ'm := Mon (fun n => lam ^ 2 * ε * γ ^ n) dI' ε (2 * k) (k + e)
  set u := A (I (-A0)) - Θ'm (I (-A0))
  set Φ' : W →ₗ[ℂ] W := (Finsupp.lapply (true, -A0) : W →ₗ[ℂ] ℂ).smulRight u
  have hAI : ∀ m, A (I m) - Φ' (I m) = single (true, ε * m + (k + e)) (dI' m) := by
    intro m
    by_cases hm : m = -A0
    · subst hm
      simp only [Φ', LinearMap.smulRight_apply, Finsupp.lapply_apply, u, I, single_eq_same, one_smul]
      rw [sub_sub_cancel]; simp [Θ'm, Mon]
    · have hmA : (m:ℂ) + A0 ≠ 0 := by
        intro h0; apply hm; exact_mod_cast (show (m:ℂ) = ((-A0 : ℤ) : ℂ) by push_cast; linear_combination h0)
      have hΦ0 : Φ' (I m) = 0 := by
        simp [Φ', I, single_apply, show ¬ (m = -A0) from hm, Ne.symm hm]
      rw [hΦ0, sub_zero]
      ext ⟨t, M⟩; rcases t with _ | _
      · have := congrArg (fun z : ℤ →₀ ℂ => z M) (hAw m hmA)
        simp only [wpL_apply, Finsupp.coe_zero, Pi.zero_apply] at this; rw [this]; simp
      · apply mul_left_cancel₀ hmA
        rw [hAc m M, single_apply]
        by_cases hM : M = ε * m + (k + e)
        · rw [if_pos hM, if_pos (by rw [hM])]
          simp only [dI']; push_cast
          have : (ε:ℂ) * m + e + k + A0 = ε * (m + A0) := by
            have : ((k + e : ℤ) : ℂ) = ((ε * A0 - A0 : ℤ) : ℂ) := by rw [hke]
            push_cast at this; linear_combination this + (A0:ℂ) * (hεC - 1) - (A0:ℂ) * (hεC - 1)
          rw [this]; linear_combination (lam * μ * γ ^ m * ((m:ℂ) + A0)) * hεC
        · rw [if_neg hM, if_neg (by intro h0; injection h0 with _ h0; exact hM h0.symm), mul_zero]
  obtain ⟨N, N', p1, p2, p3, p4, hq, hF, hA⟩ := assemble (A0:ℂ) 1 A F h
    (fun n => lam * ε * γ ^ n) (fun m => μ * γ ^ m) (fun n => lam ^ 2 * ε * γ ^ n) dI' ε k e hε
    (fun n => mul_ne_zero (mul_ne_zero hl hεne) (zpow_ne_zero _ hγ))
    (fun m => mul_ne_zero hμ (zpow_ne_zero _ hγ))
    (fun n => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl) hεne) (zpow_ne_zero _ hγ))
    (fun m => mul_ne_zero (mul_ne_zero hl hμ) (zpow_ne_zero _ hγ))
    (hLL_std lam γ ε hε hγ)
    (fun n m => by
      simp only [dI', one_mul]; rw [zpow_add₀ hγ]
      have : ((k + e : ℤ) : ℂ) = ((ε * A0 - A0 : ℤ) : ℂ) := by rw [hke]
      push_cast at this ⊢
      linear_combination (lam * μ * γ ^ n * γ ^ m * ε) * this
        + (lam * μ * γ ^ n * γ ^ m * ((m:ℂ) + A0 + n)) * hεC)
    0 Φ' (by simp)
    (fun x y => by
      simp only [Φ', LinearMap.smulRight_apply, Finsupp.lapply_apply]
      have := epsA_br A0 x y; simp only [epsA] at this; rw [this, zero_smul])
    (fun n => by simp [(hw n).1]) (fun m => by simp [hFI m])
    (fun n => by have hLt : (L n) (true, -A0) = 0 := by simp [L]
                 simp [Φ', hLt, (hw n).2]) hAI
  refine ⟨lam, γ, μ, k, e, ε, hl, hγ, hμ, hε, hke, u, N, N', p1, p2, p3, p4, hq, fun x => ?_, fun x => ?_⟩
  · rw [hF x]; simp only [LinearMap.zero_apply, add_zero]
  · rw [hA x]; simp only [Φ', LinearMap.smulRight_apply, Finsupp.lapply_apply, epsA]; rfl

end Wab
