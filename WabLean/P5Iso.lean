/-
  PART 5, §3: Theorem thm:iso — necessity ("iff") in (A), (B), (C); structures of different
  types (`⋆_B` and `∘_w`, `b = 1`) are never isomorphic.
-/
import WabLean.P4AutClasses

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

/-- Theorem thm:iso (A): `f = exp(ad kη)σ_{ε,s,γ,μ}` is an isomorphism `W_u(a,-1) → W_{u'}(a,-1)`
iff `u' = σ(u) - D_a(kA')η` (the `u''` of Lemma lem:transport). -/
theorem iso_A (a : ℂ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (u u' : W) :
    (∀ x y, Ek a k (sig ε s γ μ (dotU u x y)) = dotU u' (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y))) ↔
      u' = sig ε s γ μ u - Da a (st (eta k) (sig ε s γ μ u)) := by
  set u'' := sig ε s γ μ u - Da a (st (eta k) (sig ε s γ μ u))
  have tr : ∀ x y, Ek a k (sig ε s γ μ (dotU u x y)) =
      dotU u'' (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y)) := by
    intro x y; rw [sigma_dotU ε s γ μ hε hγ, transport]
  constructor
  · intro h
    have h1 := h (L 0) (L 0)
    rw [tr] at h1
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
    exact this.symm
  · intro h x y; rw [tr, h]

/-- Theorem thm:iso (A) in Laurent form: `A' = εA(γt^ε)` and `B' = μt^sB(γt^ε) - D_a(kA')`. -/
theorem iso_A_L (a : ℂ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (A B A' B' : ℤ →₀ ℂ) :
    (∀ x y, Ek a k (sig ε s γ μ (dotU (witt A + eta B) x y)) =
        dotU (witt A' + eta B') (Ek a k (sig ε s γ μ x)) (Ek a k (sig ε s γ μ y))) ↔
      (A' = (ε:ℂ) • phiE ε γ A ∧ B' = shiftL s (μ • phiE ε γ B) - DL a (lmul ((ε:ℂ) • phiE ε γ A) k)) := by
  rw [iso_A a k ε s γ μ hε hγ]
  have e : sig ε s γ μ (witt A + eta B) - Da a (st (eta k) (sig ε s γ μ (witt A + eta B))) =
      witt ((ε:ℂ) • phiE ε γ A) + eta (shiftL s (μ • phiE ε γ B) - DL a (lmul ((ε:ℂ) • phiE ε γ A) k)) := by
    rw [map_add, sig_witt, sig_eta, map_add, st_Iw, st_eta_eta, add_zero, Da_eta', map_sub]
    abel
  rw [e]
  constructor
  · intro h; exact witt_eta_inj h
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- Theorem thm:iso (B): for `f = (id+N)σ_{ε,s,γ,μ}` (`N` with values in `I`, vanishing on `I`),
`f` is an isomorphism `(W,·_B) → (W,·_{B'})` iff `σ(Bη) = B'η`, i.e. `B' = μt^sB(γt^ε)`. -/
theorem iso_B (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (B B' : ℤ →₀ ℂ)
    (N : W →ₗ[ℂ] W) (hN1 : ∀ x, N (DI x) = 0) (hN2 : ∀ x, DI (N x) = N x) :
    (∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (dotB B x y)) =
        dotB B' ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y))) ↔
      sig ε s γ μ (eta B) = eta B' := by
  have hL : ∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (dotB B x y)) =
      st (sig ε s γ μ (eta B)) (st (sig ε s γ μ x) (sig ε s γ μ y)) := by
    intro x y
    have hI : DI (sig ε s γ μ (dotB B x y)) = sig ε s γ μ (dotB B x y) := by
      rw [dotB_apply, ← dotB_in_I B x y, sig_I]
    rw [LinearMap.add_apply, LinearMap.id_apply, ← hI, hN1, add_zero, hI, dotB_apply,
      ← dotU_apply, sigma_dotU ε s γ μ hε hγ, dotU_apply]
  have hR : ∀ x y, dotB B' ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x))
      ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y)) = st (eta B') (st (sig ε s γ μ x) (sig ε s γ μ y)) := by
    intro x y
    simp only [dotB_apply, LinearMap.add_apply, LinearMap.id_apply]
    exact dotB_add_I B' _ _ _ _ (hN2 _) (hN2 _)
  constructor
  · intro h
    have h1 := h (L 0) (L 0)
    rw [hL, hR, sig_L0_L0 ε s γ μ hε, st_comm, st_one, st_comm, st_one] at h1
    exact h1
  · intro h x y; rw [hL, hR, h]

/-- Theorem thm:iso (C): `f = (id+N)σ` is an isomorphism `(W,⋆_B) → (W,⋆_{B'})` iff
`εσ(Bη) = B'η`, i.e. `B' = εμt^sB(γt^ε)`. -/
theorem iso_C (a : ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hs : (s:ℂ) + a = ε * a) (B B' : ℤ →₀ ℂ) (N : W →ₗ[ℂ] W) (hN1 : ∀ x, N (DI x) = 0)
    (hN2 : ∀ x, DI (N x) = N x) :
    (∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (starB a B x y)) =
        starB a B' ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y))) ↔
      (ε:ℂ) • sig ε s γ μ (eta B) = eta B' := by
  have eL : ∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (starB a B x y)) =
      (ε:ℂ) • Da a (st (sig ε s γ μ (eta B)) (st (sig ε s γ μ x) (sig ε s γ μ y))) := by
    intro x y
    have hI : sig ε s γ μ (starB a B x y) = DI (sig ε s γ μ (starB a B x y)) := by
      rw [starB_apply, ← DI_Da a, sig_I]
    rw [LinearMap.add_apply, LinearMap.id_apply, hI, hN1, add_zero, ← hI, starB_apply,
      sigma_starB a ε s γ μ hε hγ hs]
  have eR : ∀ x y, starB a B' ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x))
      ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y)) =
      Da a (st (eta B') (st (sig ε s γ μ x) (sig ε s γ μ y))) := by
    intro x y
    simp only [starB_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [dotB_add_I B' _ _ _ _ (hN2 _) (hN2 _)]
  simp only [eL, eR]
  constructor
  · intro h
    set C := (ε:ℂ) • sig ε s γ μ (eta B) - eta B'
    have hC : DI C = C := by simp only [C, map_sub, map_smul, sig_eta_I, DI_eta]
    have hZ : ∀ x y, Da a (st C (st (sig ε s γ μ x) (sig ε s γ μ y))) = 0 := by
      intro x y
      have := h x y
      simp only [C, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at this ⊢
      rw [this, sub_self]
    have h0 := hZ (L 0) (L 0)
    have h1 := hZ (L 0) (L ε)
    rw [sig_L0_L0 ε s γ μ hε] at h0
    rw [sig_L0_L1 ε s γ μ hε, map_smul, map_smul, smul_eq_zero] at h1
    have hC0 := I_zero_of_Da2 a C hC 0 h0 (by simpa using h1.resolve_left (zpow_ne_zero _ hγ))
    exact sub_eq_zero.1 hC0
  · intro h x y
    rw [← h]; simp only [map_smul, LinearMap.smul_apply]

/-! ### Structures of different types are not isomorphic (`b = 1`) -/

lemma starB_L0_Ln (a : ℂ) (B : ℤ →₀ ℂ) (n : ℤ) :
    starB a B (L 0) (L n) = eta (DL a (shiftL n B)) := by
  rw [starB_apply, st_one, show L n = witt (single n 1) by simp [L], st_Iw, Da_eta']
  congr 2; ext N; rw [shiftL_apply, lmul_single_left, one_mul]

/-- `(W(a,1), ⋆_B)` (`B ≠ 0`) and `(W(a,1), ∘_w)` are not isomorphic: no injective linear map
(in particular no automorphism of the Lie algebra) transforms `⋆_B` into `∘_w`. -/
theorem star_not_iso_circ (a : ℂ) (A0 : ℤ) (B : ℤ →₀ ℂ) (hB : B ≠ 0) (w : W) (f : W →ₗ[ℂ] W)
    (hf : Function.Injective f) : ¬ ∀ x y, f (starB a B x y) = circ A0 w (f x) (f y) := by
  intro h
  obtain ⟨hBt, hBs⟩ := dtop_spec B hB
  -- choose two indices `n₁ < n₂` with `n + dtop B + a ≠ 0`
  have good : ∀ n : ℤ, ∀ n' : ℤ, n ≠ n' → ((n + dtop B : ℤ) : ℂ) + a ≠ 0 ∨ ((n' + dtop B : ℤ) : ℂ) + a ≠ 0 := by
    intro n n' hnn'
    by_contra hc; push Not at hc
    have : ((n + dtop B : ℤ) : ℂ) = ((n' + dtop B : ℤ) : ℂ) := by linear_combination hc.1 - hc.2
    have := Int.cast_injective this; omega
  -- `v_n = D_a(t^nB)` has coefficient `(n + dtop B + a) B_top` at `n + dtop B` and vanishes above
  have vtop : ∀ n N, n + dtop B < N → DL a (shiftL n B) N = 0 := by
    intro n N hN; rw [DL_apply, shiftL_apply]
    have : B (N - n) = 0 := by by_contra h'; have := hBs _ h'; omega
    simp [this]
  have vval : ∀ n, DL a (shiftL n B) (n + dtop B) = (((n + dtop B : ℤ) : ℂ) + a) * B (dtop B) := by
    intro n; rw [DL_apply, shiftL_apply, show n + dtop B - n = dtop B by ring]
  -- pick `n₂ > n₁` with nonzero top coefficient for `n₂`, and `n₁ < n₂` arbitrary with `v_{n₁} ≠ 0`
  obtain ⟨n2, hn2⟩ : ∃ n2 : ℤ, ((n2 + dtop B : ℤ) : ℂ) + a ≠ 0 := by
    rcases good 0 1 (by norm_num) with h' | h'
    · exact ⟨0, h'⟩
    · exact ⟨1, h'⟩
  obtain ⟨n1, hn1lt, hn1⟩ : ∃ n1 : ℤ, n1 < n2 ∧ ((n1 + dtop B : ℤ) : ℂ) + a ≠ 0 := by
    rcases good (n2 - 1) (n2 - 2) (by omega) with h' | h'
    · exact ⟨n2 - 1, by omega, h'⟩
    · exact ⟨n2 - 2, by omega, h'⟩
  set v1 := eta (DL a (shiftL n1 B))
  set v2 := eta (DL a (shiftL n2 B))
  have h1 := h (L 0) (L n1)
  have h2 := h (L 0) (L n2)
  rw [starB_L0_Ln, circ_apply] at h1 h2
  set c1 := epsA A0 (f (L 0)) * epsA A0 (f (L n1))
  set c2 := epsA A0 (f (L 0)) * epsA A0 (f (L n2))
  have hcomb : f (c2 • v1 - c1 • v2) = 0 := by
    rw [map_sub, map_smul, map_smul, h1, h2, smul_smul, smul_smul, mul_comm, sub_self]
  have hz := hf (by rw [hcomb, map_zero] : f (c2 • v1 - c1 • v2) = f 0)
  -- evaluate at `(true, n2 + dtop B)`: only `v2` contributes
  have e2 := congrArg (fun z : W => z (true, n2 + dtop B)) hz
  simp only [v1, v2, Finsupp.sub_apply, Finsupp.smul_apply, eta_apply_true, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply] at e2
  rw [vtop n1 _ (by omega), vval] at e2
  have hc1 : c1 = 0 := by
    have := mul_eq_zero.1 (by linear_combination -e2 : c1 * ((((n2 + dtop B : ℤ) : ℂ) + a) * B (dtop B)) = 0)
    exact this.resolve_right (mul_ne_zero hn2 hBt)
  rw [hc1, zero_smul, sub_zero] at hz
  have e1 := congrArg (fun z : W => z (true, n1 + dtop B)) hz
  simp only [v1, Finsupp.smul_apply, eta_apply_true, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply,
    vval] at e1
  have hc2 : c2 = 0 := (mul_eq_zero.1 e1).resolve_right (mul_ne_zero hn1 hBt)
  -- now `f(v₁) = c₁ w = 0`, so `v₁ = 0`, contradiction
  have hv1 : f v1 = 0 := by rw [h1, hc1, zero_smul]
  have := hf (by rw [hv1, map_zero] : f v1 = f 0)
  have e3 := congrArg (fun z : W => z (true, n1 + dtop B)) this
  simp only [v1, eta_apply_true, vval, Finsupp.coe_zero, Pi.zero_apply] at e3
  exact mul_ne_zero hn1 hBt e3

end Wab
