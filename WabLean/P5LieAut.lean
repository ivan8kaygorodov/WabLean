/-
  PART 5, §2: Corollary cor:LieAut, necessity, for `b ∉ {0,1}`; for `b = -1` it yields the
  description `AutDescr a` used as a hypothesis in Parts 2–3, now derived from the cited
  Theorems thm:LieQDer (`HQDerG`), thm:WittQDer (`HWittQDer`), [bav16] (`HAutWitt`) and
  thm:LieDer (`HDer`).
-/
import WabLean.P5LieQAut2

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

lemma sig_eq_Mon (ε s : ℤ) (γ μ : ℂ) :
    sig ε s γ μ = Mon (fun n => (ε:ℂ) * γ ^ n) (fun m => μ * γ ^ m) ε 0 s := by
  apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [sigB, Mon]

lemma T1_one (γ μ : ℂ) (ε r : ℤ) : T1 1 γ μ ε 0 r = sig ε r γ μ := by
  apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [T1, sigB]
lemma T1'_one (γ μ : ℂ) (ε r : ℤ) : T1' 1 γ μ ε 0 r = sig ε r γ μ := by
  apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c <;> simp [T1', sigB]

/-- Corollary cor:LieAut, necessity, `b ∉ {0,1}`: every automorphism of `W(a,b)` is
`(id+N)σ_{ε,s,γ,μ}` with `N` a derivation mapping `W` into `I` and vanishing on `I`
(i.e. `N ∈ 𝒩`). -/
theorem lieAut_nec (a b : ℂ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (HQ : HQDerG a b) (HW : HWittQDer)
    (HAW : HAutWitt) (f : W ≃ₗ[ℂ] W) (hf : ∀ x y, f (br a b x y) = br a b (f x) (f y)) :
    ∃ (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧
      ∃ N : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧ IsDer a b N ∧
        ∀ x, f x = sig ε s γ μ x + N (sig ε s γ μ x) := by
  obtain ⟨lam, γ, μ, k, r, ε, hl, hγ, hμ, hε, hr, N, N', p1, p2, p3, p4, hq, hF, hA⟩ :=
    lieQAut_nec_T1 a b hb0 hb1 HQ HW HAW f f hf
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  -- compare the Witt parts of `f(L_0)`
  have wF : ∀ n, wpL (f (L n)) = single (ε * n + k) (lam * ε * γ ^ n) := by
    intro n; rw [hF, map_add, p1, add_zero, T1_eq_Mon, Mon_L, wpL_single_false]
  have wA : ∀ n, wpL (f (L n)) = single (ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n) := by
    intro n; rw [hA, map_add, p3, add_zero, T1'_eq_Mon, Mon_L, wpL_single_false]
  have e0 := (wF 0).symm.trans (wA 0)
  simp only [mul_zero, zero_add, zpow_zero, mul_one] at e0
  rw [Finsupp.single_eq_single_iff] at e0
  rcases e0 with ⟨hk, hlam⟩ | ⟨h0, -⟩
  · have hk0 : k = 0 := by omega
    have hl1 : lam = 1 := by
      have : lam * ε * (lam - 1) = 0 := by linear_combination -hlam
      have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hl hεne)
      exact sub_eq_zero.1 this
    subst hk0; subst hl1
    have hσ := sig_eq_Mon ε r γ μ
    have hbij : Function.Bijective (sig ε r γ μ) := by
      rw [hσ]; exact Mon_bij _ _ ε 0 r hε (fun n => mul_ne_zero hεne (zpow_ne_zero _ hγ))
        (fun m => mul_ne_zero hμ (zpow_ne_zero _ hγ))
    -- `N = N'`
    have hNN : ∀ y, N y = N' y := by
      intro y
      obtain ⟨x, rfl⟩ := hbij.2 y
      have h1 := hF x; have h2 := hA x
      rw [T1_one] at h1; rw [T1'_one] at h2
      have := h1.symm.trans h2
      exact add_left_cancel this
    refine ⟨ε, r, γ, μ, hε, hγ, hμ, by simpa using hr, N, p1, p2, ?_, fun x => ?_⟩
    · intro x y; rw [hNN (br a b x y)]; exact hq x y
    · rw [hF, T1_one]
  · exact absurd h0 (mul_ne_zero hl hεne)

/-- the cited Theorem thm:LieDer for `b = -1`: `Der W(a,-1) = {ad z + νD_I}`. -/
def HDerm (a : ℂ) : Prop := ∀ d : W →ₗ[ℂ] W, IsDer a (-1) d → ∃ (z : W) (ν : ℂ), d = br a (-1) z + ν • DI

/-- Corollary cor:LieAut for `b = -1`: the description `AutDescr a` (used as a hypothesis in
Parts 2–3) follows from the cited results `HQDerG`, `HWittQDer`, `HAutWitt`, `HDerm`. -/
theorem autDescr_of_cited (a : ℂ) (HQ : HQDerG a (-1)) (HW : HWittQDer) (HAW : HAutWitt)
    (HD : HDerm a) : AutDescr a := by
  intro f hf
  set fe := LinearEquiv.ofBijective f hf.2
  obtain ⟨ε, s, γ, μ, hε, hγ, hμ, hs, N, p1, p2, hNd, hfN⟩ :=
    lieAut_nec a (-1) (by norm_num) (by norm_num) HQ HW HAW fe (fun x y => hf.1 x y)
  obtain ⟨z, ν, hz⟩ := HD N hNd
  -- the Witt part of `z` vanishes
  have hzw : wpL z = 0 := by
    have hw : ∀ n, wb (wpL z) (single n 1) = 0 := by
      intro n
      have := p1 (L n)
      rw [hz, LinearMap.add_apply, LinearMap.smul_apply, show DI (L n) = 0 by simp [L], smul_zero,
        add_zero, wpL_br, show wpL (L n) = single n 1 by unfold L; exact wpL_single_false n 1] at this
      exact this
    ext i
    have c0 := wbv_coef (wpL z) 0 0 i
    have c1 := wbv_coef (wpL z) 0 1 i
    rw [hw, lmul_zero_left] at c0 c1
    simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, Finsupp.add_apply] at c0 c1 ⊢
    push_cast at c0 c1
    linear_combination c1 - c0
  have hzI : z = eta (ipL z) := by conv_lhs => rw [decompL z]; rw [hzw, map_zero, zero_add]
  -- `ν = 0`
  have hν : ν = 0 := by
    have := p2 (single 0 1)
    rw [hz, LinearMap.add_apply, LinearMap.smul_apply, hzI, br_II, zero_add, DI_eta] at this
    have := congrArg (fun x : W => x (true, 0)) this
    simpa using this
  subst hν
  refine ⟨ipL z, ε, s, γ, μ, hε, hγ, hs, ?_⟩
  apply LinearMap.ext; intro x
  have := hfN x
  simp only [fe, LinearEquiv.ofBijective_apply] at this
  rw [this, hz, zero_smul, add_zero]
  conv_lhs => rw [hzI]
  simp [Ek]

/-! ### Corollary cor:LieAut, necessity, for `b = 0` and `b = 1` -/

/-- if an automorphism `f` agrees with `σ` on `I` and has the same Witt parts, then
`f = (id+M)σ` with `M` a derivation mapping `W` into `I` and vanishing on `I`. -/
theorem aut_from_sigma (a b : ℂ) (f : W ≃ₗ[ℂ] W) (hf : ∀ x y, f (br a b x y) = br a b (f x) (f y))
    (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hμ : μ ≠ 0) (hs : (s:ℂ) + a = ε * a)
    (hI : ∀ m, f (I m) = sig ε s γ μ (I m)) (hL : ∀ n, wpL (f (L n)) = wpL (sig ε s γ μ (L n))) :
    ∃ N : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧ IsDer a b N ∧
      ∀ x, f x = sig ε s γ μ x + N (sig ε s γ μ x) := by
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hbM : Function.Bijective (Mon (fun n => (ε:ℂ) * γ ^ n) (fun m => μ * γ ^ m) ε 0 s) :=
    Mon_bij _ _ ε 0 s hε (fun n => mul_ne_zero hεne (zpow_ne_zero _ hγ)) (fun m => mul_ne_zero hμ (zpow_ne_zero _ hγ))
  have hσM := sig_eq_Mon ε s γ μ
  set σe := LinearEquiv.ofBijective _ hbM with hσe
  have hσx : ∀ x, σe x = sig ε s γ μ x := by intro x; rw [hσM]; rfl
  obtain ⟨zT, zTI⟩ := lin_zero (f.toLinearMap - σe.toLinearMap)
    (fun n => by simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub, hσx, hL, sub_self])
    (fun m => by simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, hσx, hI, sub_self])
  set N : W →ₗ[ℂ] W := (f.toLinearMap - σe.toLinearMap) ∘ₗ σe.symm.toLinearMap
  have hNσ : ∀ x, N (σe x) = f x - σe x := by intro x; simp [N]
  have hsym : ∀ Q, σe.symm (eta Q) = eta (ipL (σe.symm (eta Q))) := by
    intro Q; conv_lhs => rw [decompL (σe.symm (eta Q))]
    rw [Mon_symm_eta _ _ _ _ _ hbM Q, map_zero, zero_add]
  refine ⟨N, fun x => ?_, fun Q => ?_, fun u v => ?_, fun x => ?_⟩
  · simp only [N, LinearMap.comp_apply, LinearEquiv.coe_coe]; exact zT _
  · simp only [N, LinearMap.comp_apply, LinearEquiv.coe_coe]; rw [hsym]; exact zTI _
  · obtain ⟨x, rfl⟩ := σe.surjective u
    obtain ⟨y, rfl⟩ := σe.surjective v
    have hσhom : σe (br a b x y) = br a b (σe x) (σe y) := by
      simp only [hσx]; exact sigma_hom a b ε s γ μ hε hs hγ x y
    have hz : ∀ z, f z - σe z = eta (ipL (f z - σe z)) := by
      intro z; conv_lhs => rw [decompL (f z - σe z)]
      rw [show wpL (f z - σe z) = 0 by simpa using zT z, map_zero, zero_add]
    rw [← hσhom, hNσ, hNσ, hNσ, hf, hσhom]
    have e1 : f x = σe x + (f x - σe x) := by abel
    have e2 : f y = σe y + (f y - σe y) := by abel
    have hII : br a b (f x - σe x) (f y - σe y) = 0 := by rw [hz x, hz y, br_II]
    conv_lhs => rw [e1, e2]
    simp only [map_add, LinearMap.add_apply, hII, add_zero]
    generalize br a b (σe x) (σe y) = T1
    abel
  · rw [← hσx, hNσ]; abel

lemma witt_cmp (lam : ℂ) (ε k : ℤ) (hl : lam ≠ 0) (hε : (ε:ℂ) ≠ 0)
    (h : single k (lam * ε) = single (2 * k) (lam ^ 2 * ε)) : k = 0 ∧ lam = 1 := by
  rw [Finsupp.single_eq_single_iff] at h
  rcases h with ⟨hk, hlam⟩ | ⟨h0, -⟩
  · refine ⟨by omega, ?_⟩
    have : lam * ε * (lam - 1) = 0 := by linear_combination -hlam
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hl hε))
  · exact absurd h0 (mul_ne_zero hl hε)

/-- Corollary cor:LieAut, necessity, `b = 0`, `a ∉ ℤ`. -/
theorem lieAut_nec_b0 (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (HQ : HQDerG a 0) (HW : HWittQDer)
    (HAW : HAutWitt) (f : W ≃ₗ[ℂ] W) (hf : ∀ x y, f (br a 0 x y) = br a 0 (f x) (f y)) :
    ∃ (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧
      ∃ N : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧ IsDer a 0 N ∧
        ∀ x, f x = sig ε s γ μ x + N (sig ε s γ μ x) := by
  obtain ⟨lam, γ, μ, k, e, ε, hl, hγ, hμ, hε, N, N', p1, p2, p3, p4, hq, hF, hA⟩ :=
    lieQAut_nec_T2 a ha HQ HW HAW f f hf
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set g : ℤ → ℂ := fun m => 1 / (((ε * m + e : ℤ) : ℂ) + a)
  have wF : ∀ n, wpL (f (L n)) = single (ε * n + k) (lam * ε * γ ^ n) := by
    intro n; rw [hF, map_add, p1, add_zero]; simp [T2, L, wpL_single_false]
  have wA : ∀ n, wpL (f (L n)) = single (ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n) := by
    intro n; rw [hA, map_add, p3, add_zero]; simp [T2', L, wpL_single_false]
  obtain ⟨rfl, rfl⟩ := witt_cmp lam ε k hl hεne (by have := (wF 0).symm.trans (wA 0); simpa using this)
  -- `f` on `I`
  have fIA : ∀ m, f (I m) = single (true, ε * m + e) (ε * μ * γ ^ m) := by
    intro m; rw [hA, show T2' 1 γ μ ε 0 e (I m) = single (true, ε * m + e) (ε * μ * γ ^ m) by simp [T2', I],
      show single (true, ε * m + e) (ε * μ * γ ^ m) = eta (single (ε * m + e) (ε * μ * γ ^ m)) by simp, p4, add_zero]
  have fIF : ∀ m, f (I m) = single (true, ε * m + e) (((m:ℂ) + a) * g m * μ * γ ^ m) := by
    intro m; rw [hF, show T2 a 1 γ μ ε 0 e g (I m) = single (true, ε * m + e) (((m:ℂ) + a) * g m * μ * γ ^ m) by simp [T2, I],
      show single (true, ε * m + e) (((m:ℂ) + a) * g m * μ * γ ^ m) = eta (single (ε * m + e) (((m:ℂ) + a) * g m * μ * γ ^ m)) by simp, p2, add_zero]
  have hs : (e:ℂ) + a = ε * a := by
    have := (fIA 0).symm.trans (fIF 0)
    rw [Finsupp.single_eq_single_iff] at this
    rcases this with ⟨-, hv⟩ | ⟨h0, -⟩
    · simp only [g, zpow_zero, mul_one, Int.cast_zero, zero_add, mul_zero] at hv
      have hea : ((e:ℂ) + a) ≠ 0 := by simpa using ha e
      field_simp at hv
      linear_combination ε * hv - (e + a) * hεC
    · exact absurd h0 (by simp [hεne, hμ])
  obtain ⟨M, q1, q2, q3, q4⟩ := aut_from_sigma a 0 f hf ε e γ (ε * μ) hε hγ (mul_ne_zero hεne hμ) hs
    (fun m => by rw [fIA]; simp [sigB, I]; try ring_nf)
    (fun n => by rw [wF]; simp [sigB, L, wpL_single_false])
  exact ⟨ε, e, γ, ε * μ, hε, hγ, mul_ne_zero hεne hμ, hs, M, q1, q2, q3, q4⟩

/-- Corollary cor:LieAut, necessity, `b = 0`, `a = A0 ∈ ℤ`. -/
theorem lieAut_nec_b0Z (A0 : ℤ) (HQ : HQDerG (A0:ℂ) 0) (HW : HWittQDer) (HAW : HAutWitt)
    (f : W ≃ₗ[ℂ] W) (hf : ∀ x y, f (br (A0:ℂ) 0 x y) = br (A0:ℂ) 0 (f x) (f y)) :
    ∃ (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + A0 = ε * A0 ∧
      ∃ N : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧ IsDer (A0:ℂ) 0 N ∧
        ∀ x, f x = sig ε s γ μ x + N (sig ε s γ μ x) := by
  obtain ⟨lam, γ, μ, k, ε, hl, hγ, hμ, hε, φ, N, N', p1, p2, p3, p4, hq, hF, hA⟩ :=
    lieQAut_nec_T2Z A0 HQ HW HAW f f hf
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have wA : ∀ n, wpL (f (L n)) = single (ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n) := by
    intro n; rw [hA, map_add, p3, add_zero, Mon_L, wpL_single_false]
  have wF : ∀ n, wpL (f (L n)) = single (ε * n + k) (lam * ε * γ ^ n) := by
    intro n
    rw [hF, map_add, map_add, p1, add_zero, Mon_L, wpL_single_false, map_smul, wpL_I, smul_zero, add_zero]
  obtain ⟨rfl, rfl⟩ := witt_cmp lam ε k hl hεne (by have := (wF 0).symm.trans (wA 0); simpa using this)
  have hs : (((ε * A0 - A0 : ℤ)) : ℂ) + A0 = ε * A0 := by push_cast; ring
  obtain ⟨M, q1, q2, q3, q4⟩ := aut_from_sigma (A0:ℂ) 0 f hf ε (ε * A0 - A0) γ (ε * μ) hε hγ
    (mul_ne_zero hεne hμ) hs
    (fun m => by
      rw [hA, Mon_I, show single (true, ε * m + (0 + (ε * A0 - A0))) (1 * ε * μ * γ ^ m) = eta (single (ε * m + (0 + (ε * A0 - A0))) (1 * ε * μ * γ ^ m)) by simp, p4, add_zero]
      simp [sigB, I]; try ring_nf)
    (fun n => by rw [wF]; simp [sigB, L, wpL_single_false])
  exact ⟨ε, ε * A0 - A0, γ, ε * μ, hε, hγ, mul_ne_zero hεne hμ, hs, M, q1, q2, q3, q4⟩

/-- Corollary cor:LieAut, necessity, `b = 1`, `a ∉ ℤ`. -/
theorem lieAut_nec_b1 (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (HQ : HQDerG a 1) (HW : HWittQDer)
    (HAW : HAutWitt) (f : W ≃ₗ[ℂ] W) (hf : ∀ x y, f (br a 1 x y) = br a 1 (f x) (f y)) :
    ∃ (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧
      ∃ N : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧ IsDer a 1 N ∧
        ∀ x, f x = sig ε s γ μ x + N (sig ε s γ μ x) := by
  obtain ⟨lam, γ, μ, k, e, ε, hl, hγ, hμ, hε, N, N', p1, p2, p3, p4, hq, hF, hA⟩ :=
    lieQAut_nec_T3 a ha HQ HW HAW f f hf
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set g : ℤ → ℂ := fun m => 1 / ((m:ℂ) + a)
  have wF : ∀ n, wpL (f (L n)) = single (ε * n + k) (lam * ε * γ ^ n) := by
    intro n; rw [hF, map_add, p1, add_zero]; simp [T3, L, wpL_single_false]
  have wA : ∀ n, wpL (f (L n)) = single (ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n) := by
    intro n; rw [hA, map_add, p3, add_zero]; simp [T3', L, wpL_single_false]
  obtain ⟨rfl, rfl⟩ := witt_cmp lam ε k hl hεne (by have := (wF 0).symm.trans (wA 0); simpa using this)
  have fIF : ∀ m, f (I m) = single (true, ε * m + e) (μ * γ ^ m) := by
    intro m; rw [hF, show T3 γ μ 1 ε 0 e (I m) = single (true, ε * m + e) (μ * γ ^ m) by simp [T3, I],
      show single (true, ε * m + e) (μ * γ ^ m) = eta (single (ε * m + e) (μ * γ ^ m)) by simp, p2, add_zero]
  have fIA0 : f (I 0) = single (true, e) ((((e:ℂ)) + a) * g 0 * (1 * ε * μ)) := by
    rw [hA, show T3' a 1 γ μ ε 0 e g (I 0) = single (true, e) ((((e:ℂ)) + a) * g 0 * (1 * ε * μ)) by simp [T3', I]; congr 1; ring,
      show single (true, e) ((((e:ℂ)) + a) * g 0 * (1 * ε * μ)) = eta (single e ((((e:ℂ)) + a) * g 0 * (1 * ε * μ))) by simp, p4, add_zero]
  have hs : (e:ℂ) + a = ε * a := by
    have := (fIF 0).symm.trans fIA0
    rw [Finsupp.single_eq_single_iff] at this
    rcases this with ⟨-, hv⟩ | ⟨h0, -⟩
    · simp only [g, zpow_zero, mul_one, Int.cast_zero, zero_add, one_mul] at hv
      have ha0 : a ≠ 0 := by simpa using ha 0
      field_simp at hv
      linear_combination (-(ε:ℂ)) * hv - ((e:ℂ) + a) * hεC
    · exact absurd h0 (by simp [hμ])
  obtain ⟨M, q1, q2, q3, q4⟩ := aut_from_sigma a 1 f hf ε e γ μ hε hγ hμ hs
    (fun m => by rw [fIF]; simp [sigB, I])
    (fun n => by rw [wF]; simp [sigB, L, wpL_single_false])
  exact ⟨ε, e, γ, μ, hε, hγ, hμ, hs, M, q1, q2, q3, q4⟩

/-- Corollary cor:LieAut, necessity, `b = 1`, `a = A0 ∈ ℤ`. -/
theorem lieAut_nec_b1Z (A0 : ℤ) (HQ : HQDerG (A0:ℂ) 1) (HW : HWittQDer) (HAW : HAutWitt)
    (f : W ≃ₗ[ℂ] W) (hf : ∀ x y, f (br (A0:ℂ) 1 x y) = br (A0:ℂ) 1 (f x) (f y)) :
    ∃ (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + A0 = ε * A0 ∧
      ∃ N : W →ₗ[ℂ] W, (∀ x, wpL (N x) = 0) ∧ (∀ Q, N (eta Q) = 0) ∧ IsDer (A0:ℂ) 1 N ∧
        ∀ x, f x = sig ε s γ μ x + N (sig ε s γ μ x) := by
  obtain ⟨lam, γ, μ, k, e, ε, hl, hγ, hμ, hε, hke, u, N, N', p1, p2, p3, p4, hq, hF, hA⟩ :=
    lieQAut_nec_T3Z A0 HQ HW HAW f f hf
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have wF : ∀ n, wpL (f (L n)) = single (ε * n + k) (lam * ε * γ ^ n) := by
    intro n; rw [hF, map_add, p1, add_zero, Mon_L, wpL_single_false]
  have wA : ∀ n, wpL (f (L n)) = single (ε * n + 2 * k) (lam ^ 2 * ε * γ ^ n) := by
    intro n
    have hLt : epsA A0 (L n) = 0 := by simp [epsA, L]
    rw [hA, hLt, zero_smul, add_zero, map_add, p3, add_zero, Mon_L, wpL_single_false]
  obtain ⟨rfl, rfl⟩ := witt_cmp lam ε k hl hεne (by have := (wF 0).symm.trans (wA 0); simpa using this)
  have he : e = ε * A0 - A0 := by omega
  subst he
  have hs : (((ε * A0 - A0 : ℤ)) : ℂ) + A0 = ε * A0 := by push_cast; ring
  obtain ⟨M, q1, q2, q3, q4⟩ := aut_from_sigma (A0:ℂ) 1 f hf ε (ε * A0 - A0) γ μ hε hγ hμ hs
    (fun m => by
      rw [hF, Mon_I, show single (true, ε * m + (ε * A0 - A0)) (μ * γ ^ m) = eta (single (ε * m + (ε * A0 - A0)) (μ * γ ^ m)) by simp, p2, add_zero]
      simp [sigB, I])
    (fun n => by rw [wF]; simp [sigB, L, wpL_single_false])
  exact ⟨ε, ε * A0 - A0, γ, μ, hε, hγ, hμ, hs, M, q1, q2, q3, q4⟩

end Wab
