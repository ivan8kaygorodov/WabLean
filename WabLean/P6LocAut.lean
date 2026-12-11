/-
  PART 6: Theorem thm:LieLocAut for arbitrary `b`: every local automorphism of `W(a,b)` is an
  automorphism. The description of `Aut W(a,b)` (Corollary cor:LieAut with `𝒩 = ad I + 𝒪`)
  enters as `HAutG`.
-/
import WabLean.P6LocDer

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

/-- an automorphism of the Lie algebra `W(a,b)` -/
def IsAutB (a b : ℂ) (f : W →ₗ[ℂ] W) : Prop := IsAut a b f ∧ Function.Bijective f

/-- `id + N`, `N = ad(kη) + O ∈ 𝒩` -/
noncomputable def EN (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  LinearMap.id + br a b (eta k) + O

/-- Corollary cor:LieAut (any `b`): `Aut W(a,b) = {(id + N)σ_{ε,s,γ,μ} : N ∈ 𝒩}`. -/
def HAutG (a b : ℂ) : Prop :=
  ∀ f, IsAutB a b f → ∃ (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (O : W →ₗ[ℂ] W), (ε = 1 ∨ ε = -1) ∧
    γ ≠ 0 ∧ μ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧ IsO a b O ∧ f = EN a b k O ∘ₗ sig ε s γ μ

lemma isAutB_comp (a b : ℂ) (f g : W →ₗ[ℂ] W) (hf : IsAutB a b f) (hg : IsAutB a b g) :
    IsAutB a b (f ∘ₗ g) :=
  ⟨fun x y => by simp only [LinearMap.comp_apply]; rw [hg.1, hf.1], hf.2.comp hg.2⟩

lemma isAutB_of_inv (a b : ℂ) (f g : W →ₗ[ℂ] W) (hf : IsAut a b f)
    (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) : IsAutB a b f :=
  ⟨hf, Function.bijective_iff_has_inverse.2 ⟨g, h1, h2⟩⟩

lemma isAutB_sig (a b : ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hμ : μ ≠ 0)
    (hs : (s:ℂ) + a = ε * a) : IsAutB a b (sig ε s γ μ) :=
  isAutB_of_inv a b _ _ (fun x y => sigma_hom a b ε s γ μ hε hs hγ x y)
    (sig_inv_left ε s γ μ hε hγ hμ) (sig_inv_right ε s γ μ hε hγ hμ)

lemma N_props (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) :
    (∀ Q, (br a b (eta k) + O) (eta Q) = 0) ∧ (∀ x, wpL ((br a b (eta k) + O) x) = 0) ∧
      IsDer a b (br a b (eta k) + O) := by
  obtain ⟨hOI, hOw, hOd, -⟩ := IsO_props a b O hO
  refine ⟨fun Q => by simp [br_II, hOI], fun x => ?_, isDerB_add a b _ _ (der_ad a b _) hOd⟩
  rw [LinearMap.add_apply, map_add, hOw, add_zero, (inI_iff _).1]
  rw [decompL x]; simp only [map_add, DI_br_Iw, br_II, map_zero, add_zero]

lemma EN_app (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (x : W) :
    EN a b k O x = x + (br a b (eta k) + O) x := by
  simp only [EN, LinearMap.add_apply, LinearMap.id_apply]; abel

lemma EN_neg_app (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (x : W) :
    EN a b (-k) (-O) x = x - (br a b (eta k) + O) x := by
  simp only [EN, LinearMap.add_apply, LinearMap.id_apply, map_neg, LinearMap.neg_apply]; abel

lemma IsO_neg (a b : ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) : IsO a b (-O) := by
  have e : -O = (-1:ℂ) • O := (neg_one_smul ℂ O).symm
  rw [e]; exact IsO_smul a b (-1) O hO

lemma idN_hom (a b : ℂ) (N : W →ₗ[ℂ] W) (hd : IsDer a b N) (hII : ∀ x y, br a b (N x) (N y) = 0)
    (x y : W) : br a b x y + N (br a b x y) = br a b (x + N x) (y + N y) := by
  rw [hd x y]; simp only [map_add, LinearMap.add_apply, hII, add_zero]; abel

lemma NN_zero (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (x : W) :
    (br a b (eta k) + O) ((br a b (eta k) + O) x) = 0 := by
  obtain ⟨hI, hw, -⟩ := N_props a b k O hO
  have hN : (br a b (eta k) + O) x = eta (ipL ((br a b (eta k) + O) x)) := by
    conv_lhs => rw [decompL ((br a b (eta k) + O) x)]
    rw [hw, map_zero, zero_add]
  rw [hN, hI]

lemma EN_inv (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (x : W) :
    EN a b (-k) (-O) (EN a b k O x) = x := by
  rw [EN_neg_app, EN_app, map_add, NN_zero a b k O hO]; abel

lemma EN_inv' (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (x : W) :
    EN a b k O (EN a b (-k) (-O) x) = x := by
  rw [EN_app, EN_neg_app, map_sub, NN_zero a b k O hO]; abel

lemma isAutB_EN (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) : IsAutB a b (EN a b k O) := by
  obtain ⟨hI, hw, hd⟩ := N_props a b k O hO
  refine isAutB_of_inv a b _ (EN a b (-k) (-O)) (fun x y => ?_) (EN_inv a b k O hO) (EN_inv' a b k O hO)
  have hN : ∀ y, (br a b (eta k) + O) y = eta (ipL ((br a b (eta k) + O) y)) := by
    intro y; conv_lhs => rw [decompL ((br a b (eta k) + O) y)]
    rw [hw, map_zero, zero_add]
  rw [EN_app, EN_app, EN_app]
  exact idN_hom a b _ hd (fun x y => by rw [hN x, hN y, br_II]) x y

lemma EN_witt (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (P : ℤ →₀ ℂ) :
    EN a b k O (witt P) = witt P + eta (MB a b P k + ipL (O (witt P))) := by
  obtain ⟨-, hOw, -, -⟩ := IsO_props a b O hO
  have hOI : O (witt P) = eta (ipL (O (witt P))) := by
    conv_lhs => rw [decompL (O (witt P))]
    rw [hOw, map_zero, zero_add]
  simp only [EN, LinearMap.add_apply, LinearMap.id_apply, br_eta_witt_MB, map_add]
  rw [← hOI]; abel

lemma EN_eta (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (Q : ℤ →₀ ℂ) :
    EN a b k O (eta Q) = eta Q := by
  have := (N_props a b k O hO).1 Q
  simp only [EN, LinearMap.add_apply, LinearMap.id_apply] at this ⊢
  rw [add_assoc, this, add_zero]

lemma ENsig_witt (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (ε s : ℤ) (γ μ : ℂ)
    (P : ℤ →₀ ℂ) : wpL (EN a b k O (sig ε s γ μ (witt P))) = (ε:ℂ) • phiE ε γ P := by
  rw [sig_witt, EN_witt a b k O hO, map_add, wpL_witt, wpL_eta, add_zero]

lemma ENsig_eta (a b : ℂ) (k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) (hO : IsO a b O) (ε s : ℤ) (γ μ : ℂ)
    (Q : ℤ →₀ ℂ) : EN a b k O (sig ε s γ μ (eta Q)) = sig ε s γ μ (eta Q) := by
  rw [show sig ε s γ μ (eta Q) = eta (ipL (sig ε s γ μ (eta Q))) by
    rw [← DI_eq_eta, sig_eta_I], EN_eta a b k O hO]

/-- Theorem thm:LieLocAut (any `b`, given `HAutG`): every local automorphism of the Lie algebra
`W(a,b)` is an automorphism. -/
theorem lieLocAutB (a b : ℂ) (HAut : HAutG a b) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ f : W →ₗ[ℂ] W, IsAutB a b f ∧ Δ x = f x) : IsAutB a b Δ := by
  have form : ∀ (E : W →ₗ[ℂ] W), (∀ x, ∃ f : W →ₗ[ℂ] W, IsAutB a b f ∧ E x = f x) → ∀ x,
      ∃ (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (O : W →ₗ[ℂ] W), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ μ ≠ 0 ∧
        (s:ℂ) + a = ε * a ∧ IsO a b O ∧ E x = EN a b k O (sig ε s γ μ x) := by
    intro E hE x
    obtain ⟨f, hf, hx⟩ := hE x
    obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, rfl⟩ := HAut f hf
    exact ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hx⟩
  -- step 1: the Witt part
  set T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := wpL ∘ₗ Δ ∘ₗ witt
  obtain ⟨E, γ1, hE, hγ1, hTE⟩ := wittlocaut T (by
    intro P
    obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hx⟩ := form Δ hΔ (witt P)
    exact ⟨ε, γ, hε, hγ, by simp only [T, LinearMap.comp_apply, hx, ENsig_witt a b k O hO]⟩)
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℤ, (s0:ℂ) + a = E * a := by
    rcases hE with rfl | rfl
    · exact ⟨0, by simp⟩
    · obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hx⟩ := form Δ hΔ (witt (single 1 1))
      have h1 := hTE (single 1 1)
      simp only [T, LinearMap.comp_apply, hx, ENsig_witt a b k O hO, phiE_single] at h1
      rcases hε with rfl | rfl
      · exfalso
        have := congrArg (fun w : ℤ →₀ ℂ => w (-1)) h1
        simp [single_apply] at this
        first | exact hγ1 this | exact hγ1 this.symm | exact hγ1 (by simpa using this) | exact hγ1 (by simpa using this.symm) | simp_all
      · exact ⟨s, hs⟩
  have hs0' : ((-E * s0 : ℤ) : ℂ) + a = E * a := by
    rcases hE with rfl | rfl <;> push_cast at hs0 ⊢ <;>
      first | linear_combination hs0 | linear_combination -hs0
  set σ0 := sig E s0 γ1 1
  set σ0i := sig E (-E * s0) (γ1 ^ (-E)) ((1:ℂ)⁻¹ * γ1 ^ (E * s0))
  have hσ0 : IsAutB a b σ0 := isAutB_sig a b E s0 γ1 1 hE hγ1 one_ne_zero hs0
  have hσ0i : IsAutB a b σ0i := isAutB_sig a b E (-E * s0) _ _ hE (zpow_ne_zero _ hγ1)
    (by simp [zpow_ne_zero _ hγ1]) hs0'
  have inv1 : ∀ x, σ0i (σ0 x) = x := sig_inv_left E s0 γ1 1 hE hγ1 one_ne_zero
  have inv2 : ∀ x, σ0 (σ0i x) = x := sig_inv_right E s0 γ1 1 hE hγ1 one_ne_zero
  -- step 2: `Δ₁ = σ₀⁻¹Δ` fixes Witt parts
  set Δ1 := σ0i ∘ₗ Δ
  have hΔ1 : ∀ x, ∃ f : W →ₗ[ℂ] W, IsAutB a b f ∧ Δ1 x = f x := by
    intro x; obtain ⟨f, hf, hx⟩ := hΔ x
    exact ⟨σ0i ∘ₗ f, isAutB_comp a b _ _ hσ0i hf, by simp [Δ1, hx]⟩
  have hW1 : ∀ P, wpL (Δ1 (witt P)) = P := by
    intro P
    have hT := hTE P
    simp only [T, LinearMap.comp_apply] at hT
    have hdec := decompL (Δ (witt P))
    rw [hT] at hdec
    have e : witt ((E:ℂ) • phiE E γ1 P) = σ0 (witt P) := by rw [sig_witt]
    simp only [Δ1, LinearMap.comp_apply]
    rw [hdec, map_add, e, inv1, map_add, wpL_witt, wpL_of_I _ (sig_eta_I _ _ _ _ _), add_zero]
  -- step 3: the `I`-part on Witt elements: Lemma lem:localinner-b
  set U : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := ipL ∘ₗ Δ1 ∘ₗ witt
  obtain ⟨k0, O0, hO0, hk0⟩ := localinnerB a b U (by
    intro P
    obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hx⟩ := form Δ1 hΔ1 (witt P)
    have hw := hW1 P
    rw [hx, ENsig_witt a b k O hO] at hw
    refine ⟨k, O, hO, ?_⟩
    simp only [U, LinearMap.comp_apply, hx, sig_witt, hw, EN_witt a b k O hO, map_add, ipL_witt,
      ipL_eta, zero_add])
  have hO0n : IsO a b (-O0) := IsO_neg a b O0 hO0
  set Δ2 := EN a b (-k0) (-O0) ∘ₗ Δ1
  have hΔ2 : ∀ x, ∃ f : W →ₗ[ℂ] W, IsAutB a b f ∧ Δ2 x = f x := by
    intro x; obtain ⟨f, hf, hx⟩ := hΔ1 x
    exact ⟨EN a b (-k0) (-O0) ∘ₗ f, isAutB_comp a b _ _ (isAutB_EN a b (-k0) (-O0) hO0n) hf, by simp [Δ2, hx]⟩
  have hP2 : ∀ P, Δ2 (witt P) = witt P := by
    intro P
    have hu := hk0 P
    simp only [U, LinearMap.comp_apply] at hu
    have hdec := decompL (Δ1 (witt P))
    rw [hW1, hu] at hdec
    have hE0 : witt P + (br a b (eta k0) (witt P) + O0 (witt P)) = EN a b k0 O0 (witt P) := by
      simp only [EN, LinearMap.add_apply, LinearMap.id_apply]; abel
    rw [hE0] at hdec
    simp only [Δ2, LinearMap.comp_apply]; rw [hdec, EN_inv a b k0 O0 hO0]
  have hQ2 : ∀ Q, Δ2 (eta Q) = eta (ipL (Δ2 (eta Q))) := by
    intro Q
    obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hx⟩ := form Δ2 hΔ2 (eta Q)
    have hI : DI (Δ2 (eta Q)) = Δ2 (eta Q) := by rw [hx, ENsig_eta a b k O hO, sig_eta_I]
    rw [← DI_eq_eta, hI]
  -- step 4: the `I`-part on `I` is scalar (Corollary cor:scalar)
  set H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := ipL ∘ₗ Δ2 ∘ₗ eta
  obtain ⟨μ0, hμ0s⟩ := scalarB a b H (by
    intro Q n M hn hM
    set P : ℤ →₀ ℂ := single n 1 + single (n + (n * M + 1)) 1
    obtain ⟨k, ε, s, γ, μ, O, hε, hγ, hμ, hs, hO, hx⟩ := form Δ2 hΔ2 (witt P + eta Q)
    have hlhs : Δ2 (witt P + eta Q) = witt P + eta (H Q) := by
      rw [map_add, hP2, hQ2]; rfl
    rw [hlhs, map_add (sig ε s γ μ), map_add (EN a b k O), ENsig_eta a b k O hO, sig_witt,
      EN_witt a b k O hO] at hx
    have hw := congrArg wpL hx
    simp only [map_add, wpL_witt, wpL_eta, add_zero, wpL_of_I _ (sig_eta_I _ _ _ _ _)] at hw
    obtain ⟨rfl, rfl⟩ := fix_P n M hn hM ε γ hε hγ hw.symm
    have hs00 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by linear_combination hs)
    subst hs00
    simp only [phiE_one, Int.cast_one, one_smul, sig_one_eta] at hx
    have hi := congrArg ipL hx
    simp only [map_add, map_smul, ipL_witt, ipL_eta, zero_add] at hi
    refine ⟨μ, k, O, hO, ?_⟩
    change H Q - μ • Q = MB a b P k + ipL (O (witt P))
    rw [hi]; abel)
  have hμ0 : μ0 ≠ 0 := by
    intro h0
    obtain ⟨f, hf, hx⟩ := hΔ2 (eta (single 0 1))
    have e := hμ0s (single 0 1)
    simp only [H, LinearMap.comp_apply] at e
    have : f (eta (single 0 1)) = 0 := by rw [← hx, hQ2, e, h0, zero_smul, map_zero]
    have : eta (single 0 1) = 0 := hf.2.1 (by rw [this, map_zero])
    have := congrArg (fun w : W => w (true, 0)) this
    simp at this
  have hΔ2eq : ∀ x, Δ2 x = sig 1 0 1 μ0 x := by
    intro x
    rw [decompL x, map_add, map_add, hP2, hQ2, sig_one_witt, sig_one_eta]
    have e := hμ0s (ipL x)
    simp only [H, LinearMap.comp_apply] at e
    rw [e, map_smul]
  -- conclusion
  have hΔeq : Δ = σ0 ∘ₗ EN a b k0 O0 ∘ₗ sig 1 0 1 μ0 := by
    refine LinearMap.ext (fun x => ?_)
    simp only [LinearMap.comp_apply]
    rw [← hΔ2eq]
    simp only [Δ2, Δ1, LinearMap.comp_apply]
    rw [EN_inv' a b k0 O0 hO0, inv2]
  rw [hΔeq]
  exact isAutB_comp a b _ _ hσ0 (isAutB_comp a b _ _ (isAutB_EN a b k0 O0 hO0)
    (isAutB_sig a b 1 0 1 μ0 (Or.inl rfl) one_ne_zero hμ0 (by simp)))

end Wab
