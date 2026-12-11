/-
  PART 2, §6, b = -1: 2-local automorphisms.
  * Lemma lem:test-m (E); Lemma lem:2locaut-core-m; Theorem thm:2locaut for W(a,-1),
    assuming the description of Aut W(a,-1) (Corollary cor:LieAut: f = exp(ad kη)∘σ_{ε,s,γ,μ},
    proved in §2 from cited results) as hypothesis `HAut`.
-/
import WabLean.P2Local
import WabLean.P2Aut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-- an automorphism of the Lie algebra `W(a,-1)`: a bijective homomorphism. -/
def IsAutW (a : ℂ) (f : W →ₗ[ℂ] W) : Prop := IsAut a (-1) f ∧ Function.Bijective f

/-- the description of `Aut W(a,-1)` (Corollary cor:LieAut), used as a hypothesis. -/
def AutDescr (a : ℂ) : Prop :=
  ∀ f, IsAutW a f → ∃ (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧
    (s:ℂ) + a = ε * a ∧ f = Ek a k ∘ₗ sig ε s γ μ

lemma sig_id (x : W) : sig 1 0 1 1 x = x := by
  wind x i c => obtain ⟨_|_, n⟩ := i <;> simp [sigB]

lemma br_eta_false (a : ℂ) (k : ℤ →₀ ℂ) (z : W) (N : ℤ) : (br a (-1) (eta k) z) (false, N) = 0 := by
  induction k using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single l c =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
    | single j d => obtain ⟨_|_, n⟩ := j <;> simp [brB, single_apply]

lemma Ek_false (a : ℂ) (k : ℤ →₀ ℂ) (z : W) (N : ℤ) : (Ek a k z) (false, N) = z (false, N) := by
  simp [Ek, br_eta_false]

lemma vt_eq (i j0 : ℤ) : vt i j0 = single (false, i) 1 + single (false, i+1) 1 + single (true, j0) 1 := by
  simp [vt, Pt]

/-- Lemma lem:test-m (E): if `f = exp(ad kη)∘σ_{ε,s,γ,μ}` fixes `v_i` (`i ≥ 0`,
`j₀ + a ≠ 1 + 2i`), then `σ = id` and `M_a(P_i)k = 0`. -/
theorem test_m_E (a : ℂ) (j0 i : ℤ) (hi : 0 ≤ i) (hj0 : (j0:ℂ) + a ≠ 1 + 2 * i)
    (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hs : (s:ℂ) + a = ε * a)
    (hf : Ek a k (sig ε s γ μ (vt i j0)) = vt i j0) :
    ε = 1 ∧ s = 0 ∧ γ = 1 ∧ μ = 1 ∧ br a (-1) (eta k) (witt (Pt i)) = 0 := by
  have hW : ∀ N, (sig ε s γ μ (vt i j0)) (false, N) = (vt i j0) (false, N) := by
    intro N; rw [← Ek_false a k, hf]
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · exfalso; subst h
      have := hW (i+1)
      rw [vt_eq] at this
      simp [sigB, single_apply] at this
      split_ifs at this <;> first | omega | simp_all
  subst hε1
  have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by linear_combination hs)
  subst hs0
  have hγ1 : γ = 1 := by
    have e1 := hW (i+1); have e0 := hW i
    rw [vt_eq] at e1 e0
    simp [sigB, single_apply] at e1 e0
    have h1 : γ ^ (i+1) = 1 := by simpa using e1
    have h0 : γ ^ i = 1 := by simpa using e0
    rw [zpow_add₀ hγ, h0, one_mul, zpow_one] at h1; exact h1
  subst hγ1
  -- the `I`-part
  have hsig : sig 1 0 1 μ (vt i j0) = witt (Pt i) + μ • eta (single j0 1) := by
    rw [vt_eq]; simp [sigB, Pt]
  rw [hsig] at hf
  simp only [Ek, LinearMap.add_apply, LinearMap.id_apply, map_add, map_smul, br_II, smul_zero,
    add_zero] at hf
  have hk : br a (-1) (eta k) (witt (Pt i)) = (1 - μ) • eta (single j0 1) := by
    have := hf; simp only [vt] at this
    linear_combination (norm := module) this
  have hμ : μ = 1 := by
    by_contra hμ
    have h1 : (1 - μ) ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
    apply hj0
    apply lem_test_m_A a i j0 ((1 - μ)⁻¹ • k)
    rw [← witt_Pt, map_smul, map_smul, LinearMap.smul_apply, hk, smul_smul, inv_mul_cancel₀ h1,
      one_smul]; simp [I]
  subst hμ
  exact ⟨rfl, rfl, rfl, rfl, by rw [hk]; simp⟩

/-- `Δ` is a 2-local automorphism of `W(a,-1)`. -/
def IsTwoLocalAut (a : ℂ) (Δ : W → W) : Prop :=
  ∀ x y, ∃ f : W →ₗ[ℂ] W, IsAutW a f ∧ Δ x = f x ∧ Δ y = f y

/-- an automorphism fixing `v_i` is `id + ad(kη)` with `M_a(P_i)k = 0`. -/
lemma aut_fix (a : ℂ) (j0 i : ℤ) (hi : 0 ≤ i) (hj0 : (j0:ℂ) + a ≠ 1 + 2 * i) (HAut : AutDescr a)
    (f : W →ₗ[ℂ] W) (hf : IsAutW a f) (hv : f (vt i j0) = vt i j0) :
    ∃ k : ℤ →₀ ℂ, (∀ x, f x = x + br a (-1) (eta k) x) ∧ br a (-1) (eta k) (witt (Pt i)) = 0 := by
  obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, rfl⟩ := HAut f hf
  obtain ⟨rfl, rfl, rfl, rfl, hk⟩ := test_m_E a j0 i hi hj0 k ε s γ μ hε hγ hs hv
  exact ⟨k, fun x => by simp [Ek, sig_id], hk⟩

/-- Lemma lem:2locaut-core-m. -/
theorem core_2locaut (a : ℂ) (j0 i : ℤ) (hi : 0 ≤ i) (hj0 : (j0:ℂ) + a ≠ 1 + 2 * i)
    (hj0' : (j0:ℂ) + a ≠ 1 + 2 * (i + 1)) (HAut : AutDescr a)
    (Δ : W → W) (hΔ : IsTwoLocalAut a Δ) (h0 : Δ (vt i j0) = vt i j0)
    (h1 : Δ (vt (i+1) j0) = vt (i+1) j0) (P Q : ℤ →₀ ℂ) (hP : ¬ (P ≠ 0 ∧ inPi i P)) :
    Δ (witt P + eta Q) = witt P + eta Q := by
  obtain ⟨f, hf, hfx, hfv⟩ := hΔ (witt P + eta Q) (vt i j0)
  obtain ⟨f', hf', hfx', hfv'⟩ := hΔ (witt P + eta Q) (vt (i+1) j0)
  rw [h0] at hfv; rw [h1] at hfv'
  obtain ⟨k, hk, hkP⟩ := aut_fix a j0 i hi hj0 HAut f hf hfv.symm
  obtain ⟨k', hk', hkP'⟩ := aut_fix a j0 (i+1) (by omega) (by push_cast; exact hj0') HAut f' hf' hfv'.symm
  have e1 : Δ (witt P + eta Q) = witt P + eta Q + br a (-1) (eta k) (witt P) := by
    rw [hfx, hk]; simp [br_II]
  have e2 : br a (-1) (eta k) (witt P) = br a (-1) (eta k') (witt P) := by
    have : Δ (witt P + eta Q) = witt P + eta Q + br a (-1) (eta k') (witt P) := by
      rw [hfx', hk']; simp [br_II]
    rw [e1] at this; exact add_left_cancel this
  rw [e1]
  by_contra hne
  have hne' : br a (-1) (eta k) (witt P) ≠ 0 := by intro h; apply hne; rw [h, add_zero]
  have hP0 : P ≠ 0 := by intro h; apply hne'; rw [h]; simp
  have hk0 : k ≠ 0 := by intro h; apply hne'; rw [h]; simp
  have hk0' : k' ≠ 0 := by intro h; apply hne'; rw [e2, h]; simp
  have hPi : Pt i ≠ 0 := by
    intro h; have := congrArg (fun P : ℤ →₀ ℂ => P i) h; simp [Pt, single_apply] at this
  have hPi' : Pt (i+1) ≠ 0 := by
    intro h; have := congrArg (fun P : ℤ →₀ ℂ => P (i+1)) h; simp [Pt, single_apply] at this
  rcases kernels_B a (Pt i) k hPi hkP with h | ⟨m, hm, κ1, hκ1⟩
  · exact hk0 h
  rcases kernels_B a (Pt (i+1)) k' hPi' hkP' with h | ⟨m', hm', κ2, hκ2⟩
  · exact hk0' h
  have hmm : m' = m := by exact_mod_cast (by linear_combination hm' - hm : (m':ℂ) = m)
  subst hmm
  have hκ1ne : κ1 ≠ 0 := by intro h; apply hk0; rw [hκ1, h, zero_smul]
  set X := κ1 • Pt i - κ2 • Pt (i+1)
  have hsh : k - k' = shiftL m' X := by rw [hκ1, hκ2]; ext N; simp [X, shiftL_apply]
  have hzero : br a (-1) (eta (k - k')) (witt P) = 0 := by
    simp only [map_sub, LinearMap.sub_apply]; rw [e2, sub_self]
  rw [hsh, Mprop_B a m' hm' X P] at hzero
  have hzero' : br 0 (-1) (eta X) (witt P) = 0 := by
    rw [← st_L_cancel' (br 0 (-1) (eta X) (witt P)) m', hzero, map_zero]
  have hX : X ≠ 0 := fun h => hκ1ne (test_m_B1 i κ1 κ2 h).1
  rcases kernels_B 0 P X hP0 hzero' with h | ⟨m3, hm3, κ3, hκ3⟩
  · exact hX h
  have hm30 : m3 = 0 := by exact_mod_cast (by linear_combination hm3 : (m3:ℂ) = 0)
  subst hm30
  have hXP : X = κ3 • P := by rw [hκ3]; ext N; simp [shiftL_apply]
  have hκ3 : κ3 ≠ 0 := by intro h; apply hX; rw [hXP, h, zero_smul]
  apply hP
  refine ⟨hP0, κ3⁻¹ * κ1, -(κ3⁻¹ * κ2), ?_⟩
  have : P = κ3⁻¹ • X := by rw [hXP, smul_smul, inv_mul_cancel₀ hκ3, one_smul]
  rw [this]; simp only [X, smul_sub, smul_smul]; module

/-- Theorem thm:2locaut, `b = -1`: every 2-local automorphism of `W(a,-1)` is an automorphism
(given the description of `Aut W(a,-1)`, Corollary cor:LieAut, as hypothesis `HAut`). -/
theorem thm_2locaut (a : ℂ) (j0 : ℤ) (hj : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → (j0:ℂ) + a ≠ 1 + 2 * i)
    (HAut : AutDescr a) (Δ : W → W) (hΔ : IsTwoLocalAut a Δ) :
    ∃ g : W →ₗ[ℂ] W, IsAutW a g ∧ ∀ x, Δ x = g x := by
  obtain ⟨g, hg, hg0, hg1⟩ := hΔ (vt 0 j0) (vt 1 j0)
  refine ⟨g, hg, ?_⟩
  set G := LinearEquiv.ofBijective g hg.2
  have hGinv : ∀ x, g (G.symm x) = x := fun x => G.apply_symm_apply x
  have hGinv' : ∀ x, G.symm (g x) = x := fun x => G.symm_apply_apply x
  -- `G⁻¹ ∘ f` is an automorphism for every automorphism `f`
  have comp : ∀ f, IsAutW a f → IsAutW a (G.symm.toLinearMap ∘ₗ f) := by
    intro f hf
    refine ⟨fun x y => ?_, G.symm.bijective.comp hf.2⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    apply G.injective
    rw [LinearEquiv.apply_symm_apply,
      show G (br a (-1) (G.symm (f x)) (G.symm (f y))) = g (br a (-1) (G.symm (f x)) (G.symm (f y))) from rfl,
      hg.1, hGinv, hGinv, hf.1]
  set Δ' : W → W := fun x => G.symm (Δ x)
  have hΔ' : IsTwoLocalAut a Δ' := by
    intro x y
    obtain ⟨f, hf, hx, hy⟩ := hΔ x y
    exact ⟨G.symm.toLinearMap ∘ₗ f, comp f hf, by simp [Δ', hx], by simp [Δ', hy]⟩
  have e0 : Δ' (vt 0 j0) = vt 0 j0 := by simp only [Δ', hg0]; exact hGinv' _
  have e1 : Δ' (vt (0+1) j0) = vt (0+1) j0 := by simp only [Δ', zero_add, hg1]; exact hGinv' _
  have hj0 := hj 0 le_rfl (by norm_num)
  have hj1 : (j0:ℂ) + a ≠ 1 + 2 * ((0:ℤ) + 1) := by have := hj 1 (by norm_num) (by norm_num); push_cast at this ⊢; simpa using this
  have c0 := core_2locaut a j0 0 le_rfl (by simpa using hj0) (by push_cast at hj1 ⊢; simpa using hj1) HAut Δ' hΔ' e0 e1
  have hPt_ne : ∀ i, Pt i ≠ 0 := by
    intro i h; have := congrArg (fun P : ℤ →₀ ℂ => P i) h; simp [Pt, single_apply] at this
  have e2 : Δ' (vt 2 j0) = vt 2 j0 := c0 (Pt 2) (single j0 1) (fun h => test_m_B3.1 h.2)
  have e3 : Δ' (vt (2+1) j0) = vt (2+1) j0 := c0 (Pt 3) (single j0 1) (fun h => test_m_B3.2 h.2)
  have c2 := core_2locaut a j0 2 (by norm_num) (by have := hj 2 (by norm_num) (by norm_num); simpa using this)
    (by have := hj 3 (by norm_num) (by norm_num); push_cast at this ⊢; norm_num at this ⊢; exact this)
    HAut Δ' hΔ' e2 e3
  intro x
  have hx : Δ' x = x := by
    rw [decomp x]
    by_cases h : wpart x ≠ 0 ∧ inPi 0 (wpart x)
    · apply c2
      rintro ⟨hP, hP2⟩
      exact h.1 (test_m_B2 _ h.2 hP2)
    · exact c0 _ _ h
  have := congrArg g hx
  simp only [Δ', hGinv] at this
  exact this

end Wab
