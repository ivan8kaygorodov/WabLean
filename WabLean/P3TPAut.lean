/-
  PART 3, §6: local and 2-local automorphisms of the transposed Poisson algebras W_u(a,-1).
  * Theorem thm:TPLocAut for W_u(a,-1); Theorem thm:2locaut for W_u(a,-1).
-/
import WabLean.P3Aut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-- `f` is an automorphism of the transposed Poisson algebra `W_u(a,-1)`. -/
def IsAutU (a : ℂ) (u : W) (f : W →ₗ[ℂ] W) : Prop :=
  IsAutW a f ∧ ∀ x y, f (dotU u x y) = dotU u (f x) (f y)

lemma br_eta_eta_x2 (a : ℂ) (k k' : ℤ →₀ ℂ) (x : W) :
    br a (-1) (eta k) (br a (-1) (eta k') x) = 0 := by
  wind k i c => wind k' j d => wind x l e => obtain ⟨_|_, m⟩ := l <;> simp [brB]

lemma Ek_comp (a : ℂ) (k k' : ℤ →₀ ℂ) (x : W) : Ek a k (Ek a k' x) = Ek a (k + k') x := by
  simp only [Ek, LinearMap.add_apply, LinearMap.id_apply, map_add, LinearMap.add_apply,
    br_eta_eta_x2]; abel

lemma Da_eta (a : ℂ) (Y : ℤ →₀ ℂ) : Da a (eta Y) = eta (MopB a (single 0 1) Y) := by
  rw [← Dfull_eta]
  induction Y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single n c => simp [DaB, DfullB]

/-- `exp(ad kη)` preserves `·_u` iff `D_a(kA) = 0` (`A` the Witt part of `u`). -/
lemma Ek_pres_iff (a : ℂ) (k : ℤ →₀ ℂ) (u : W) :
    (∀ x y, Ek a k (dotU u x y) = dotU u (Ek a k x) (Ek a k y)) ↔
      MopB a (single 0 1) (lmul (wpL u) k) = 0 := by
  have h := TPAut_A_minus1 a k 1 0 1 1 (Or.inl rfl) one_ne_zero u
  simp only [sig_id] at h
  rw [h]
  have e : Da a (st (eta k) u) = eta (MopB a (single 0 1) (lmul (wpL u) k)) := by
    conv_lhs => rw [decompL u]
    rw [map_add, st_Iw, st_eta_eta, add_zero, Da_eta]
  rw [e, sub_eq_self]
  constructor
  · intro h0; exact eta_injective (by rw [h0, map_zero])
  · intro h0; rw [h0, map_zero]

/-- the inverse of a bijective product-preserving map preserves the product. -/
lemma symm_pres (u : W) (G : W ≃ₗ[ℂ] W) (hG : ∀ x y, G (dotU u x y) = dotU u (G x) (G y)) :
    ∀ x y, G.symm (dotU u x y) = dotU u (G.symm x) (G.symm y) := by
  intro x y
  apply G.injective
  rw [LinearEquiv.apply_symm_apply, hG, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Theorem thm:TPLocAut, `b = -1`: every local automorphism of `W_u(a,-1)` is an automorphism
of `W_u(a,-1)` (given the description of `Aut W(a,-1)` as hypothesis `HAut`). -/
theorem tpLocAut (a : ℂ) (j0 : ℤ) (hj : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → (j0:ℂ) + a ≠ 1 + 2 * i)
    (HAut : AutDescr a) (u : W) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ g : W →ₗ[ℂ] W, IsAutU a u g ∧ Δ x = g x) : IsAutU a u Δ := by
  have hW : IsAutW a Δ := lieLocAut a HAut Δ (fun x => by
    obtain ⟨g, hg, hx⟩ := hΔ x; exact ⟨g, hg.1, hx⟩)
  refine ⟨hW, ?_⟩
  -- `Δ = g_i ∘ exp(ad k_i η)` with `M_a(P_i)k_i = 0`
  have dec : ∀ i : ℤ, 0 ≤ i → i ≤ 1 → ∃ (g : W ≃ₗ[ℂ] W) (k : ℤ →₀ ℂ),
      (∀ x y, g (dotU u x y) = dotU u (g x) (g y)) ∧
      br a (-1) (eta k) (witt (Pt i)) = 0 ∧ ∀ x, Δ x = g (Ek a k x) := by
    intro i hi0 hi1
    obtain ⟨g, hg, hx⟩ := hΔ (vt i j0)
    set G := LinearEquiv.ofBijective g hg.1.2
    have hGg : ∀ x, G x = g x := fun _ => rfl
    have hfix : (G.symm.toLinearMap ∘ₗ Δ) (vt i j0) = vt i j0 := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hx]
      rw [← hGg, LinearEquiv.symm_apply_apply]
    have haut : IsAutW a (G.symm.toLinearMap ∘ₗ Δ) := by
      refine ⟨fun x y => ?_, G.symm.bijective.comp hW.2⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      apply G.injective
      rw [LinearEquiv.apply_symm_apply, hGg (br a (-1) _ _), hg.1.1, ← hGg, ← hGg,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hW.1]
    obtain ⟨k, hk, hkP⟩ := aut_fix a j0 i hi0 (hj i hi0 (by omega)) HAut _ haut hfix
    refine ⟨G, k, fun x y => by rw [hGg, hGg, hGg]; exact hg.2 x y, hkP, fun x => ?_⟩
    have := hk x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [show Ek a k x = x + br a (-1) (eta k) x by simp [Ek], ← this, LinearEquiv.apply_symm_apply]
  obtain ⟨G0, k0, hG0, hk0, hΔ0⟩ := dec 0 le_rfl (by norm_num)
  obtain ⟨G1, k1, hG1, hk1, hΔ1⟩ := dec 1 (by norm_num) le_rfl
  -- `exp(ad (k₁-k₀)η) = G₁⁻¹ G₀` preserves `·_u`
  have hφ : ∀ x, Ek a (k1 + -k0) x = G1.symm (G0 x) := by
    intro x
    have h1 := hΔ0 (Ek a (-k0) x)
    have h2 := hΔ1 (Ek a (-k0) x)
    rw [Ek_inv'] at h1
    rw [h1] at h2
    have := congrArg G1.symm h2
    rw [LinearEquiv.symm_apply_apply, Ek_comp] at this
    exact this.symm
  have hpres : ∀ x y, Ek a (k1 + -k0) (dotU u x y) = dotU u (Ek a (k1 + -k0) x) (Ek a (k1 + -k0) y) := by
    intro x y; rw [hφ, hφ, hφ, hG0, symm_pres u G1 hG1]
  have hD := (Ek_pres_iff a (k1 + -k0) u).1 hpres
  -- hence `D_a(k₀A) = 0`
  set A := wpL u
  have hk0A : MopB a (single 0 1) (lmul A k0) = 0 := by
    by_cases hA : A = 0
    · rw [hA, lmul_comm, lmul_zero_right, map_zero]
    by_cases hz0 : k0 = 0
    · rw [hz0, lmul_zero_right, map_zero]
    have hPi : ∀ i, Pt i ≠ 0 := by
      intro i h; have := congrArg (fun P : ℤ →₀ ℂ => P i) h; simp [Pt, single_apply] at this
    by_cases hz1 : k1 = 0
    · rw [hz1, zero_add, show -k0 = (-1:ℂ) • k0 by simp, lmul_smul_right, map_smul] at hD
      simpa using hD
    exfalso
    rcases kernels_B a (Pt 0) k0 (hPi 0) hk0 with h | ⟨m, hm, κ0, hκ0⟩
    · exact hz0 h
    rcases kernels_B a (Pt 1) k1 (hPi 1) hk1 with h | ⟨m', hm', κ1, hκ1⟩
    · exact hz1 h
    have hmm : m' = m := by exact_mod_cast (by linear_combination hm' - hm : (m':ℂ) = m)
    subst hmm
    have hκ0ne : κ0 ≠ 0 := by intro h; apply hz0; rw [hκ0, h, zero_smul]
    have e : k1 + -k0 = shiftL m' ((-κ0) • Pt 0 + κ1 • Pt 1) := by
      rw [hκ0, hκ1]; ext N
      simp only [shiftL_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
      ring
    rw [e, lmul_shift, Da_shift a m' hm', lmul_comm] at hD
    have hd0 : MopB 0 (single 0 1) (lmul ((-κ0) • Pt 0 + κ1 • Pt 1) A) = 0 := by
      have := congrArg (shiftL (-m')) hD
      have inv : ∀ R, shiftL (-m') (shiftL m' R) = R := by intro R; ext N; simp [shiftL_apply]
      rw [inv] at this; rw [this]; ext N; simp [shiftL_apply]
    exact hκ0ne (neg_eq_zero.1 (test_m_C 0 (-κ0) κ1 A hA hd0).1)
  have hE0 := (Ek_pres_iff a k0 u).2 hk0A
  intro x y
  rw [hΔ0, hΔ0, hΔ0, hE0, hG0]

/-- Theorem thm:2locaut for `W_u(a,-1)`: every 2-local automorphism of the transposed Poisson
algebra `W_u(a,-1)` is an automorphism of it. -/
theorem tp2locaut (a : ℂ) (j0 : ℤ) (hj : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → (j0:ℂ) + a ≠ 1 + 2 * i)
    (HAut : AutDescr a) (u : W) (Δ : W → W)
    (hΔ : ∀ x y, ∃ g : W →ₗ[ℂ] W, IsAutU a u g ∧ Δ x = g x ∧ Δ y = g y) :
    ∃ g : W →ₗ[ℂ] W, IsAutU a u g ∧ ∀ x, Δ x = g x := by
  obtain ⟨g, hg, hgx⟩ := thm_2locaut a j0 hj HAut Δ (fun x y => by
    obtain ⟨f, hf, h1, h2⟩ := hΔ x y; exact ⟨f, hf.1, h1, h2⟩)
  refine ⟨g, tpLocAut a j0 hj HAut u g (fun x => ?_), hgx⟩
  obtain ⟨f, hf, h1, -⟩ := hΔ x x
  exact ⟨f, hf, by rw [← hgx, h1]⟩

end Wab
