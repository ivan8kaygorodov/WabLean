/-
  PART 9, §3: the isomorphism problem as an orbit problem.
  `IsoP a b m m'`: the algebras `(W(a,b), m)` and `(W(a,b), m')` are isomorphic, i.e. there is a
  bijective automorphism `g` of the Lie algebra `W(a,b)` with `g(m(x,y)) = m'(g x, g y)`.
  Theorem thm:iso: isomorphism ⟺ the parameters `(A,B)` are related by the action of `Aut W(a,b)`.
  The direction "action ⇒ isomorphism" needs no hypotheses; the converse uses the description of
  `Aut W(a,b)` (Corollary cor:LieAut), which enters as `HAutG a b`, resp. `AutDescr a` for `b = -1`.
-/
import WabLean.P8AutD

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

/-! ### Isomorphism of products on `W(a,b)` -/

/-- `(W(a,b), m) ≅ (W(a,b), m')`: an automorphism of the Lie algebra transforming `m` into `m'`. -/
def IsoP (a b : ℂ) (m m' : W →ₗ[ℂ] W →ₗ[ℂ] W) : Prop :=
  ∃ g : W →ₗ[ℂ] W, IsAutB a b g ∧ ∀ x y, g (m x y) = m' (g x) (g y)

theorem isoP_refl (a b : ℂ) (m : W →ₗ[ℂ] W →ₗ[ℂ] W) : IsoP a b m m :=
  ⟨LinearMap.id, ⟨fun _ _ => rfl, Function.bijective_id⟩, fun _ _ => rfl⟩

theorem isoP_trans {a b : ℂ} {m m' m'' : W →ₗ[ℂ] W →ₗ[ℂ] W} (h : IsoP a b m m') (h' : IsoP a b m' m'') :
    IsoP a b m m'' := by
  obtain ⟨g, hg, hgm⟩ := h
  obtain ⟨g', hg', hgm'⟩ := h'
  exact ⟨g' ∘ₗ g, isAutB_comp a b g' g hg' hg, fun x y => by simp only [LinearMap.comp_apply, hgm, hgm']⟩

theorem isoP_symm {a b : ℂ} {m m' : W →ₗ[ℂ] W →ₗ[ℂ] W} (h : IsoP a b m m') : IsoP a b m' m := by
  obtain ⟨g, hg, hgm⟩ := h
  set e := LinearEquiv.ofBijective g hg.2
  have hs : ∀ z, g (e.symm z) = z := fun z => e.apply_symm_apply z
  refine ⟨(e.symm : W →ₗ[ℂ] W), ⟨fun x y => ?_, e.symm.bijective⟩, fun x y => ?_⟩
  · apply e.injective
    show g (e.symm _) = g (br a b (e.symm x) (e.symm y))
    rw [hs, hg.1, hs, hs]
  · apply e.injective
    show g (e.symm _) = g (m (e.symm x) (e.symm y))
    rw [hs, hgm, hs, hs]

/-! ### The action `B ↦ μt^sB(γt^ε)` in coordinates -/

/-- admissible `(ε,s)`: `ε = ±1` and `s + a = εa`, i.e. `(ε,s) = (1,0)` or `(-1,-2a)`. -/
lemma admP_cases (a : ℂ) (ε s : ℤ) (hε : ε = 1 ∨ ε = -1) (hs : (s:ℂ) + a = ε * a) :
    (ε = 1 ∧ s = 0) ∨ (ε = -1 ∧ (s:ℂ) = -2 * a) := by
  rcases hε with rfl | rfl
  · left; refine ⟨rfl, ?_⟩; exact_mod_cast (show (s:ℂ) = 0 by push_cast at hs; linear_combination hs)
  · right; refine ⟨rfl, ?_⟩; push_cast at hs; linear_combination hs

/-- `β'_N = μγ^{ε(N-s)}β_{ε(N-s)}` for `B' = μt^sB(γt^ε)`. -/
lemma act_apply (ε s : ℤ) (hε : ε = 1 ∨ ε = -1) (γ μ : ℂ) (B : ℤ →₀ ℂ) (N : ℤ) :
    shiftL s (μ • phiE ε γ B) N = μ * γ ^ (ε * (N - s)) * B (ε * (N - s)) := by
  rw [shiftL_apply, Finsupp.smul_apply, smul_eq_mul]
  have := phiE_apply_mul ε hε γ B (ε * (N - s))
  rw [show ε * (ε * (N - s)) = N - s by rcases hε with rfl | rfl <;> ring] at this
  rw [this]; ring

lemma act_ne_zero_iff (ε s : ℤ) (hε : ε = 1 ∨ ε = -1) (γ μ : ℂ) (hγ : γ ≠ 0) (hμ : μ ≠ 0)
    (B : ℤ →₀ ℂ) (N : ℤ) : shiftL s (μ • phiE ε γ B) N ≠ 0 ↔ B (ε * (N - s)) ≠ 0 := by
  rw [act_apply ε s hε]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]),
    fun h => mul_ne_zero (mul_ne_zero hμ (zpow_ne_zero _ hγ)) h⟩

lemma act_trivial (B : ℤ →₀ ℂ) : shiftL 0 ((1:ℂ) • phiE 1 1 B) = B := by
  rw [shiftL_zero, one_smul, phiE_one]

/-! ### Theorem thm:iso, (B) and (C): `·_B` and `⋆_B` -/

lemma iso_dotB_of (a b : ℂ) (B B' : ℤ →₀ ℂ) (h : BAct a B B') : IsoP a b (dotB B) (dotB B') := by
  obtain ⟨ε, s, γ, μ, hε, hγ, hμ, hs, hB⟩ := h
  refine ⟨sig ε s γ μ, isAutB_sig a b ε s γ μ hε hγ hμ hs, fun x y => ?_⟩
  have h0 : ∀ x : W, DI ((0 : W →ₗ[ℂ] W) x) = (0 : W →ₗ[ℂ] W) x := by simp
  have := (iso_B ε s γ μ hε hγ B B' 0 (by simp) h0).2 hB.symm
  simpa using this x y

/-- Theorem thm:iso (B), as a classification statement: for every `b`, `(W(a,b),·_B) ≅ (W(a,b),·_{B'})`
iff `B' = μt^sB(γt^ε)` (eq:B-act). -/
theorem iso_dotB_iff (a b : ℂ) (HAut : HAutG a b) (B B' : ℤ →₀ ℂ) :
    IsoP a b (dotB B) (dotB B') ↔ BAct a B B' := by
  refine ⟨fun ⟨g, hg, hgp⟩ => ?_, iso_dotB_of a b B B'⟩
  obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hge⟩ := HAut g hg
  obtain ⟨hNI, hNw, -⟩ := N_props a b k O hO
  set N := br a b (eta k) + O
  have hN1 : ∀ x, N (DI x) = 0 := fun x => by rw [DI_eq_eta]; exact hNI _
  have hN2 : ∀ x, DI (N x) = N x := fun x => (inI_iff _).2 (hNw x)
  have hEN : EN a b k O = LinearMap.id + N := by simp only [EN, N]; abel
  have key := (iso_B ε s γ μ hε hγ B B' N hN1 hN2).1 (fun x y => by
    have := hgp x y
    rw [hge, hEN] at this
    simpa using this)
  exact ⟨ε, s, γ, μ, hε, hγ, hμ, hs, key.symm⟩

lemma iso_starB_of (a : ℂ) (B B' : ℤ →₀ ℂ) (h : BAct a B B') : IsoP a 1 (starB a B) (starB a B') := by
  obtain ⟨ε, s, γ, μ, hε, hγ, hμ, hs, hB⟩ := h
  have hεε : (ε:ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεμ : (ε:ℂ) * μ ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hμ
  refine ⟨sig ε s γ ((ε:ℂ) * μ), isAutB_sig a 1 ε s γ _ hε hγ hεμ hs, fun x y => ?_⟩
  have h0 : ∀ x : W, DI ((0 : W →ₗ[ℂ] W) x) = (0 : W →ₗ[ℂ] W) x := by simp
  have := (iso_C a ε s γ ((ε:ℂ) * μ) hε hγ hs B B' 0 (by simp) h0).2 (by
    rw [sig_eta_smul, smul_smul, hεε, one_smul, hB])
  simpa using this x y

/-- Theorem thm:iso (C), as a classification statement: `(W(a,1),⋆_B) ≅ (W(a,1),⋆_{B'})` iff
`B' = μt^sB(γt^ε)` (eq:B-act; the sign `ε` is absorbed into `μ`). -/
theorem iso_starB_iff (a : ℂ) (HAut : HAutG a 1) (B B' : ℤ →₀ ℂ) :
    IsoP a 1 (starB a B) (starB a B') ↔ BAct a B B' := by
  refine ⟨fun ⟨g, hg, hgp⟩ => ?_, iso_starB_of a B B'⟩
  obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hge⟩ := HAut g hg
  obtain ⟨hNI, hNw, -⟩ := N_props a 1 k O hO
  set N := br a 1 (eta k) + O
  have hN1 : ∀ x, N (DI x) = 0 := fun x => by rw [DI_eq_eta]; exact hNI _
  have hN2 : ∀ x, DI (N x) = N x := fun x => (inI_iff _).2 (hNw x)
  have hEN : EN a 1 k O = LinearMap.id + N := by simp only [EN, N]; abel
  have key := (iso_C a ε s γ μ hε hγ hs B B' N hN1 hN2).1 (fun x y => by
    have := hgp x y
    rw [hge, hEN] at this
    simpa using this)
  refine ⟨ε, s, γ, (ε:ℂ) * μ, hε, hγ, mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hμ, hs, ?_⟩
  rw [sig_eta_smul, key]

/-- `⋄_B`: the product `·_B` for `b ≠ 1` and `⋆_B` for `b = 1`. -/
noncomputable def diaB (a b : ℂ) (B : ℤ →₀ ℂ) : W →ₗ[ℂ] W →ₗ[ℂ] W :=
  if b = 1 then starB a B else dotB B

lemma iso_diaB_of (a b : ℂ) (B B' : ℤ →₀ ℂ) (h : BAct a B B') : IsoP a b (diaB a b B) (diaB a b B') := by
  unfold diaB
  split_ifs with hb
  · subst hb; exact iso_starB_of a B B' h
  · exact iso_dotB_of a b B B' h

/-- Theorem thm:iso, "in particular": `(W,⋄_B) ≅ (W,⋄_{B'})` iff (eq:B-act). -/
theorem iso_diaB_iff (a b : ℂ) (HAut : HAutG a b) (B B' : ℤ →₀ ℂ) :
    IsoP a b (diaB a b B) (diaB a b B') ↔ BAct a B B' := by
  unfold diaB
  split_ifs with hb
  · subst hb; exact iso_starB_iff a HAut B B'
  · exact iso_dotB_iff a b HAut B B'

/-! ### Theorem thm:iso (A): `b = -1`, `u = A + Bη` -/

/-- the action of `exp(ad kη)σ_{ε,s,γ,μ}` on `u = A + Bη` (Theorem thm:iso (A)):
`A' = εA(γt^ε)`, `B' = μt^sB(γt^ε) - D_a(kA')`. -/
def UAct (a : ℂ) (A B A' B' : ℤ →₀ ℂ) : Prop :=
  ∃ (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧
    A' = (ε:ℂ) • phiE ε γ A ∧ B' = shiftL s (μ • phiE ε γ B) - DL a (lmul A' k)

/-- `W_u(a,-1)` with `u = A + Bη` -/
noncomputable def Wu (A B : ℤ →₀ ℂ) : W →ₗ[ℂ] W →ₗ[ℂ] W := dotU (witt A + eta B)

lemma iso_Wu_of (a : ℂ) (A B A' B' : ℤ →₀ ℂ) (h : UAct a A B A' B') :
    IsoP a (-1) (Wu A B) (Wu A' B') := by
  obtain ⟨k, ε, s, γ, μ, hε, hγ, hμ, hs, hA, hB⟩ := h
  refine ⟨Ek a k ∘ₗ sig ε s γ μ, isAutW_comp a _ _ (isAutW_Ek a k) (isAutW_sig a ε s γ μ hε hγ hμ hs),
    fun x y => ?_⟩
  have := (iso_A_L a k ε s γ μ hε hγ A B A' B').2 ⟨hA, by rw [hB, hA]⟩ x y
  simpa only [Wu, LinearMap.comp_apply] using this

/-- Theorem thm:iso (A), as a classification statement: `W_{(A,B)}(a,-1) ≅ W_{(A',B')}(a,-1)` iff
`A' = εA(γt^ε)` and `B' = μt^sB(γt^ε) - D_a(kA')` for admissible parameters. -/
theorem iso_Wu_iff (a : ℂ) (AD : AutDescr a) (A B A' B' : ℤ →₀ ℂ) :
    IsoP a (-1) (Wu A B) (Wu A' B') ↔ UAct a A B A' B' := by
  refine ⟨fun ⟨g, hg, hgp⟩ => ?_, iso_Wu_of a A B A' B'⟩
  obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, hge⟩ := AD g hg
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h1 : g (eta (single 0 1)) = 0 := by
      rw [hge, LinearMap.comp_apply, sig_eta, zero_smul, shiftL]; simp [Ek_eta]
    have := hg.2.1 (h1.trans (map_zero g).symm)
    have h2 := congrArg (fun z : W => z (true, 0)) this
    simp [eta] at h2
  obtain ⟨h1, h2⟩ := (iso_A_L a k ε s γ μ hε hγ A B A' B').1 (fun x y => by
    have := hgp x y
    rw [hge] at this
    simpa only [Wu, LinearMap.comp_apply] using this)
  exact ⟨k, ε, s, γ, μ, hε, hγ, hμ, hs, h1, by rw [h2, h1]⟩

/-- the parameters `ε = γ = μ = 1`, `s = 0`: `W_{(A,B)} ≅ W_{(A,B - D_a(kA))}` for every `k`. -/
lemma uact_k (a : ℂ) (A B k : ℤ →₀ ℂ) : UAct a A B A (B - DL a (lmul A k)) :=
  ⟨k, 1, 0, 1, 1, Or.inl rfl, one_ne_zero, one_ne_zero, by simp, by
    rw [Int.cast_one, one_smul, phiE_one], by rw [act_trivial]⟩

end Wab
