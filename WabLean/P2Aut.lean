/-
  PART 2, §5 (Automorphisms and related maps).
  * Theorem thm:TPQAut (A) (twist (T1), structures ·_B), (B) (twist (T2), b = 0),
    (C) (twist (T3), b = 1, structures ⋆_B), (D) (structures ∘_w, abstract criterion),
    (E) (b = -1, reduction to Aut W_u given Corollary cor:LieQAut-m);
  * Corollary cor:TPAut (A) for b = -1 (f = exp(ad kη)σ) and for b ≠ ±1 (f = (id+N)σ),
    (C) (structures ∘_w), with the scalar κ_f = μγ^{-a}.
  The condition `μ t^s B(γt^ε) = t^{(1+b)k} B` of the paper is written as
  `σ_{ε,r-k,γ,μ}(Bη) = Bη` with `r = s - bk` (both say `μγ^iβ_i = β_{εi+s-(1+b)k}`).
-/
import WabLean.P2Der
import WabLean.Twists

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

lemma st_L_cancel (z : W) (j : ℤ) : st (st z (L j)) (L (-j)) = z := by
  rw [st_assoc]
  have : st (L j) (L (-j)) = L 0 := by simp [L, stB]
  rw [this, st_comm, st_one]

/-! ### Theorem thm:TPQAut (A): twist (T1) and `·_B` -/

theorem TPQAut_A_identity (lam γ μ : ℂ) (ε k r : ℤ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (B : ℤ →₀ ℂ) (x y : W) :
    T1' lam γ μ ε k r (st (eta B) (st x y)) =
      st (sig ε (r - k) γ μ (eta B)) (st (T1 lam γ μ ε k r x) (T1 lam γ μ ε k r y)) := by
  wind B i c => wind x j d => wind y l e =>
    rcases hε with rfl | rfl <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, n⟩ := l <;>
      simp [T1, T1', stB, sigB, zpow_add₀ hγ] <;> coef_tac

/-- Theorem thm:TPQAut (A): the twist (T1) is a quasi-automorphism of `(W(a,b),·_B)` iff
`μ t^s B(γt^ε) = t^{(1+b)k} B`. -/
theorem TPQAut_A (lam γ μ : ℂ) (ε k r : ℤ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hl : lam ≠ 0)
    (B : ℤ →₀ ℂ) :
    (∀ x y, T1' lam γ μ ε k r (dotB B x y) = dotB B (T1 lam γ μ ε k r x) (T1 lam γ μ ε k r y)) ↔
      sig ε (r - k) γ μ (eta B) = eta B := by
  constructor
  · intro h
    have h1 := h (L 0) (L 0)
    rw [dotB_apply, dotB_apply, TPQAut_A_identity lam γ μ ε k r hε hγ] at h1
    have e : st (T1 lam γ μ ε k r (L 0)) (T1 lam γ μ ε k r (L 0)) = (lam^2) • L (2*k) := by
      rcases hε with rfl | rfl <;> simp [T1, L, stB] <;> coef_tac
    rw [e, map_smul, map_smul] at h1
    have h2 := congrArg (fun z => st z (L (-(2*k)))) (smul_right_injective W (pow_ne_zero 2 hl) h1)
    simp only [st_L_cancel] at h2
    exact h2
  · intro h x y
    rw [dotB_apply, dotB_apply, TPQAut_A_identity lam γ μ ε k r hε hγ, h]

/-! ### Theorem thm:TPQAut (B): twist (T2), `b = 0` -/

theorem TPQAut_B_identity (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (hε : ε = 1 ∨ ε = -1)
    (hγ : γ ≠ 0) (hl : lam ≠ 0) (B : ℤ →₀ ℂ) (x y : W) :
    T2' lam γ μ ε k e (st (eta B) (st x y)) =
      lam⁻¹ • st (sig ε (e - k) γ (ε * μ) (eta B)) (st (T2 a lam γ μ ε k e g x) (T2 a lam γ μ ε k e g y)) := by
  wind B i c => wind x j d => wind y l f =>
    rcases hε with rfl | rfl <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, n⟩ := l <;>
      simp [T2, T2', stB, sigB, zpow_add₀ hγ] <;>
      (ext ⟨t, p⟩; rcases t with _ | _ <;> simp [single_apply] <;> split_ifs <;>
        first | omega | (subst_vars; (try push_cast); field_simp; ring1) | (field_simp; ring1) | (subst_vars; field_simp) | (simp_all; done))

/-- Theorem thm:TPQAut (B): the twist (T2) is a quasi-automorphism of `(W(a,0),·_B)` iff
`εμ t^e B(γt^ε) = λ t^k B`. -/
theorem TPQAut_B (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hl : lam ≠ 0) (B : ℤ →₀ ℂ) :
    (∀ x y, T2' lam γ μ ε k e (dotB B x y) =
        dotB B (T2 a lam γ μ ε k e g x) (T2 a lam γ μ ε k e g y)) ↔
      sig ε (e - k) γ (ε * μ) (eta B) = lam • eta B := by
  have e0 : st (T2 a lam γ μ ε k e g (L 0)) (T2 a lam γ μ ε k e g (L 0)) = (lam^2) • L (2*k) := by
    rcases hε with rfl | rfl <;> simp [T2, L, stB] <;> coef_tac
  constructor
  · intro h
    have h1 := h (L 0) (L 0)
    rw [dotB_apply, dotB_apply, TPQAut_B_identity a lam γ μ ε k e g hε hγ hl, e0] at h1
    simp only [map_smul, smul_smul] at h1
    have h2 := congrArg (fun z => (lam⁻¹ * lam^2)⁻¹ • st z (L (-(2*k)))) h1
    simp only [map_smul, LinearMap.smul_apply, st_L_cancel, smul_smul] at h2
    have hc : (lam⁻¹ * lam ^ 2)⁻¹ * (lam⁻¹ * lam ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
    rw [hc, one_smul] at h2
    rw [h2]; field_simp
    try module
  · intro h x y
    rw [dotB_apply, dotB_apply, TPQAut_B_identity a lam γ μ ε k e g hε hγ hl, h, map_smul,
      LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-! ### Theorem thm:TPQAut (C): twist (T3), `b = 1`, `⋆_B` -/

theorem TPQAut_C_identity (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (hε : ε = 1 ∨ ε = -1)
    (hγ : γ ≠ 0) (hl : lam ≠ 0) (hg : ∀ m : ℤ, g m * ((m:ℂ) + a) = 1) (B : ℤ →₀ ℂ) (x y : W) :
    T3' a lam γ μ ε k e g (Da a (st (eta B) (st x y))) =
      lam⁻¹ • Da a (st (sig ε (e - k) γ (ε * μ) (eta B)) (st (T3 γ μ lam ε k e x) (T3 γ μ lam ε k e y))) := by
  wind B i c => wind x j d => wind y l f =>
    rcases hε with rfl | rfl <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, n⟩ := l <;>
      simp [T3, T3', stB, sigB, DaB, zpow_add₀ hγ] <;>
      (ext ⟨t, p⟩; rcases t with _ | _ <;> simp [single_apply] <;> split_ifs <;>
        first
        | omega
        | (field_simp; ring1)
        | (subst_vars
           have h1 := hg (i + (m + n)); push_cast at h1
           have hl' : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hl
           first
           | linear_combination ((c * d * f * lam * μ * γ^m * γ^n * γ^i * ((m:ℂ) + n + i + k + e + a))) * h1 - ((c * d * f * lam * μ * γ^m * γ^n * γ^i * ((m:ℂ) + n + i + k + e + a))) * hl'
           | linear_combination (-(c * d * f * lam * μ * γ^m * γ^n * γ^i * ((m:ℂ) + n + i + k + e + a))) * h1 - (-(c * d * f * lam * μ * γ^m * γ^n * γ^i * ((m:ℂ) + n + i + k + e + a))) * hl'
           | linear_combination ((c * d * f * lam * μ * γ^m * γ^n * γ^i * (-(m:ℂ) - n - i + k + e + a))) * h1 - ((c * d * f * lam * μ * γ^m * γ^n * γ^i * (-(m:ℂ) - n - i + k + e + a))) * hl'
           | linear_combination (-(c * d * f * lam * μ * γ^m * γ^n * γ^i * (-(m:ℂ) - n - i + k + e + a))) * h1 - (-(c * d * f * lam * μ * γ^m * γ^n * γ^i * (-(m:ℂ) - n - i + k + e + a))) * hl')
        | (simp_all; done))

/-! ### Theorem thm:TPQAut (D): structures `∘_w` (abstract criterion) -/

/-- Theorem thm:TPQAut (D), first part: `(A,F)` satisfies `A(x∘_w y) = F(x)∘_w F(y)` iff
`ε∘F = κε` and `A(w) = κ²w` for some `κ`. -/
theorem circ_qaut_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (ε : V →ₗ[ℂ] ℂ)
    (hε : ∃ x0, ε x0 ≠ 0) (w : V) (hw : w ≠ 0) (A F : V →ₗ[ℂ] V) :
    (∀ x y, A ((ε x * ε y) • w) = (ε (F x) * ε (F y)) • w) ↔
      ∃ κ : ℂ, (∀ x, ε (F x) = κ * ε x) ∧ A w = (κ^2) • w := by
  obtain ⟨x1, hx1⟩ := hε
  set x0 := (ε x1)⁻¹ • x1
  have h0 : ε x0 = 1 := by simp [x0, inv_mul_cancel₀ hx1]
  constructor
  · intro h
    refine ⟨ε (F x0), fun x => ?_, ?_⟩
    · set x' := x - ε x • x0
      have hx' : ε x' = 0 := by simp [x', h0]
      have := h x' x'
      rw [hx', zero_mul, zero_smul, map_zero] at this
      have hF : ε (F x') = 0 := by
        by_contra hc
        exact hw ((smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero hc hc))
      simp only [x', map_sub, map_smul, smul_eq_mul] at hF
      linear_combination hF
    · have := h x0 x0
      rw [h0, mul_one, one_smul] at this
      rw [this]; ring_nf
  · rintro ⟨κ, hF, hA⟩ x y
    rw [map_smul, hA, hF, hF, smul_smul]; ring_nf

/-! ### Theorem thm:TPQAut (E), `b = -1` -/

/-- Theorem thm:TPQAut (E): for `F = R_w ∘ f`, `A = R_{w²} ∘ f` with `w` invertible
(this form is given by Corollary cor:LieQAut-m), `(A,F)` preserves `·_u` iff `f` does. -/
theorem TPQAut_E (u w w' : W) (hw : st w w' = L 0) (f : W →ₗ[ℂ] W) :
    (∀ x y, st (st w w) (f (dotU u x y)) = dotU u (st w (f x)) (st w (f y))) ↔
      (∀ x y, f (dotU u x y) = dotU u (f x) (f y)) := by
  have two : ∀ p q, st (st w p) (st w q) = st w (st w (st p q)) := by
    intro p q; rw [st_assoc, st_left_comm p w q]
  have key : ∀ x y, dotU u (st w (f x)) (st w (f y)) = st (st w w) (dotU u (f x) (f y)) := by
    intro x y; simp only [dotU_apply]
    rw [two, st_left_comm u w, st_left_comm u w, st_assoc w w]
  have r1 : ∀ z, st z (L 0) = z := fun z => by rw [st_comm, st_one]
  have four : ∀ p q r t, st (st p q) (st r t) = st (st p r) (st q t) := by
    intro p q r t; rw [st_assoc, st_left_comm q r t, ← st_assoc]
  have hww : st (st w' w') (st w w) = L 0 := by
    rw [four, st_comm w' w, hw, st_one]
  have inv : ∀ z, st (st w' w') (st (st w w) z) = z := by
    intro z; rw [← st_assoc, hww, st_one]
  constructor
  · intro h x y
    have := congrArg (st (st w' w')) (h x y)
    rw [key, inv, inv] at this; exact this
  · intro h x y; rw [key, h]

/-! ### Corollary cor:TPAut -/

lemma st_I_I (q : W) (hq : DI q = q) : st q q = 0 := by
  rw [← hq]
  have : ∀ v z : W, st (DI v) (DI z) = 0 := by
    intro v z
    wind v i c => wind z j d => obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [stB]
  exact this q q

/-- `L_0 + q` with `q ∈ I` is invertible with inverse `L_0 - q`. -/
lemma unit_cancel (v q : W) (hq : DI q = q) : st (st v (L 0 + q)) (L 0 - q) = v := by
  rw [st_assoc]
  have : st (L 0 + q) (L 0 - q) = L 0 := by
    simp only [map_add, map_sub, LinearMap.add_apply, st_one, st_comm q (L 0), st_I_I q hq]
    abel
  rw [this, st_comm, st_one]

/-- Corollary cor:TPAut (A), `b = -1`: `f = exp(ad kη) ∘ σ_{ε,s,γ,μ}` is an automorphism of
`(W(a,-1),·_u)` iff `u = σ(u) - D_a(kA')η`, i.e. `A = εA(γt^ε)` and `B = μt^sB(γt^ε) - D_a(kA)`. -/
theorem TPAut_A_minus1 (a : ℂ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (u : W) :
    (∀ x y, Ek a k (sig ε s γ μ (dotU u x y)) = dotU u (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y))) ↔
      sig ε s γ μ u - Da a (st (eta k) (sig ε s γ μ u)) = u := by
  set u' := sig ε s γ μ u - Da a (st (eta k) (sig ε s γ μ u))
  have tr : ∀ x y, Ek a k (sig ε s γ μ (dotU u x y)) =
      dotU u' (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y)) := by
    intro x y; rw [sigma_dotU ε s γ μ hε hγ, transport]
  constructor
  · intro h
    have h1 := h (L 0) (L 0)
    rw [tr] at h1
    -- X = f(L_0) = ε(L_0 + [kη, L_0])
    set q := br a (-1) (eta k) (L 0)
    have hq : DI q = q := by
      simp only [q]
      have : ∀ k' : ℤ →₀ ℂ, DI (br a (-1) (eta k') (L 0)) = br a (-1) (eta k') (L 0) := by
        intro k'; wind k' i c => simp [L, brB]
      exact this k
    have hX : Ek a k (sig ε s γ μ (L 0)) = (ε:ℂ) • (L 0 + q) := by
      have : sig ε s γ μ (L 0) = (ε:ℂ) • L 0 := by
        rcases hε with rfl | rfl <;> simp [L, sigB]
      rw [this]; simp [Ek, q, smul_add]
    have hε2 : ((ε:ℂ))^2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsq : st (L 0 + q) (L 0 + q) = L 0 + (2:ℂ) • q := by
      simp only [map_add, LinearMap.add_apply, st_one, st_comm q (L 0), st_I_I q hq, add_zero]
      module
    have sq : st ((ε:ℂ) • (L 0 + q)) ((ε:ℂ) • (L 0 + q)) = L 0 + (2:ℂ) • q := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rw [hsq, show (ε:ℂ) * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_smul]
    rw [hX, dotU_apply, dotU_apply, sq] at h1
    have hq2 : DI ((2:ℂ) • q) = (2:ℂ) • q := by rw [map_smul, hq]
    have := congrArg (fun z => st z (L 0 - (2:ℂ) • q)) h1
    simp only [unit_cancel _ _ hq2] at this
    exact this
  · intro h x y; rw [tr, h]

/-- Corollary cor:TPAut (A), `b ≠ ±1` (and Lemma lem:sigma): `f = (id+N)∘σ` with `N` taking
values in `I` and killing `I` is an automorphism of `(W(a,b),·_B)` iff `σ(Bη) = Bη`,
i.e. `μ t^s B(γt^ε) = B`. -/
theorem TPAut_A_dotB (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (B : ℤ →₀ ℂ)
    (N : W →ₗ[ℂ] W) (hN1 : ∀ x, N (DI x) = 0) (hN2 : ∀ x, DI (N x) = N x) :
    (∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (dotB B x y)) =
        dotB B ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y))) ↔
      sig ε s γ μ (eta B) = eta B := by
  have sigI : ∀ z, DI (sig ε s γ μ (DI z)) = sig ε s γ μ (DI z) := by
    intro z; wind z i c => obtain ⟨_|_, n⟩ := i <;> simp [sigB]
  have hL : ∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (dotB B x y)) =
      st (sig ε s γ μ (eta B)) (st (sig ε s γ μ x) (sig ε s γ μ y)) := by
    intro x y
    have hI : DI (sig ε s γ μ (dotB B x y)) = sig ε s γ μ (dotB B x y) := by
      rw [dotB_apply, ← dotB_in_I B x y, sigI]
    rw [LinearMap.add_apply, LinearMap.id_apply, ← hI, hN1, add_zero, hI, dotB_apply,
      ← dotU_apply, sigma_dotU ε s γ μ hε hγ, dotU_apply]
  have vN : ∀ z w, st (eta B) (st (N z) w) = 0 := fun z w => by rw [← hN2]; exact dotB_I_left B _ w
  have vN' : ∀ z w, st (eta B) (st w (N z)) = 0 := fun z w => by rw [st_comm w]; exact vN z w
  have hR : ∀ x y, dotB B ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y)) =
      st (eta B) (st (sig ε s γ μ x) (sig ε s γ μ y)) := by
    intro x y
    simp only [dotB_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, vN, vN', add_zero]
  have e0 : st (sig ε s γ μ (L 0)) (sig ε s γ μ (L 0)) = L 0 := by
    rcases hε with rfl | rfl <;> simp [L, sigB, stB]
  constructor
  · intro h
    have h1 := h (L 0) (L 0)
    rw [hL, hR, e0, st_comm, st_one, st_comm, st_one] at h1
    exact h1
  · intro h x y; rw [hL, hR, h]

/-- Corollary cor:TPAut (C): for `b = 1`, `a = A ∈ ℤ`, `ε_a ∘ σ_{ε,s,γ,μ} = μγ^{-a} ε_a`
(`s = εa - a`); together with `circ_qaut_iff` (with `A = F = f`) this gives
`f ∈ Aut(W,∘_w)` iff `f(w) = (μγ^{-a})² w` for `f = (id+N)σ`, `ε_a ∘ N = 0`. -/
theorem epsA_sigma (A ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hs : s = ε * A - A) (x : W) :
    epsA A (sig ε s γ μ x) = (μ * γ ^ (-A)) * epsA A x := by
  unfold epsA
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]; ring
  | single i c =>
    subst hs
    rcases hε with rfl | rfl <;> obtain ⟨_|_, n⟩ := i <;> simp [sigB, single_apply, zpow_neg] <;>
      split_ifs <;> first | (exfalso; omega) | ring1 | (rw [show n = -A by omega]; simp [zpow_neg]; ring1) | simp_all

end Wab
