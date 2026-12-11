/-
  PART 8: Theorem thm:aut-classes (D), the bound: for `wid(A) ≥ 1` and `0 ≠ B ∈ ℂ[t^{±1}]_J`,
  the group `Aut W_{(A,B)}(a,-1)` is finite of order `g'` or `2g'`: the orientation-reversing
  automorphisms form at most one coset of the orientation-preserving ones.
  The description of `Aut W(a,-1)` (Corollary cor:LieAut) enters as `AutDescr a`.
-/
import WabLean.P8CircDer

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

lemma DIfix_false (y : W) (h : DI y = y) (N : ℤ) : y (false, N) = 0 := by
  rw [← h, DI_apply]; simp

lemma Ek_zero (a : ℂ) (x : W) : Ek a 0 x = x := by simp [Ek]

lemma sig_L0' (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) : sig ε s γ μ (L 0) = (ε:ℂ) • L 0 := by
  rcases hε with rfl | rfl <;> simp [L, sigB]

/-- the orientation `ε` of an automorphism: the coefficient of `L_0` in `f(L_0)` -/
noncomputable def ori (f : W →ₗ[ℂ] W) : ℂ := f (L 0) (false, 0)

lemma aut_props (a : ℂ) (HAut : AutDescr a) (f : W →ₗ[ℂ] W) (hf : IsAutW a f) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ DI (f (L 0) - (ε:ℂ) • L 0) = f (L 0) - (ε:ℂ) • L 0 ∧
      ∀ y, DI y = y → ∀ N, f y (false, N) = 0 := by
  obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, rfl⟩ := HAut f hf
  refine ⟨ε, hε, ?_, fun y hy N => ?_⟩
  · have : (Ek a k ∘ₗ sig ε s γ μ) (L 0) - (ε:ℂ) • L 0 = (ε:ℂ) • br a (-1) (eta k) (L 0) := by
      simp only [LinearMap.comp_apply, sig_L0' ε s γ μ hε, Ek, map_smul, LinearMap.add_apply,
        LinearMap.id_apply, smul_add]; abel
    rw [this, map_smul, show L 0 = witt (single 0 1) by simp [L], DI_br_Iw]
  · have hz : DI (sig ε s γ μ y) = sig ε s γ μ y := by
      have := sig_I ε s γ μ y; rwa [hy] at this
    simp only [LinearMap.comp_apply, Ek, LinearMap.add_apply, LinearMap.id_apply, Finsupp.add_apply,
      br_eta_false, add_zero]
    exact DIfix_false _ hz N

lemma ori_eq (a : ℂ) (HAut : AutDescr a) (f : W →ₗ[ℂ] W) (hf : IsAutW a f) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ori f = ε ∧ DI (f (L 0) - (ε:ℂ) • L 0) = f (L 0) - (ε:ℂ) • L 0 ∧
      ∀ y, DI y = y → ∀ N, f y (false, N) = 0 := by
  obtain ⟨ε, hε, h1, h2⟩ := aut_props a HAut f hf
  refine ⟨ε, hε, ?_, h1, h2⟩
  have := DIfix_false _ h1 0
  have hL : (L 0) (false, 0) = 1 := by simp [L]
  rw [Finsupp.sub_apply, Finsupp.smul_apply, hL, smul_eq_mul, mul_one] at this
  unfold ori; linear_combination this

lemma ori_pm (a : ℂ) (HAut : AutDescr a) (f : W →ₗ[ℂ] W) (hf : IsAutW a f) : ori f = 1 ∨ ori f = -1 := by
  obtain ⟨ε, hε, h, -⟩ := ori_eq a HAut f hf
  rcases hε with rfl | rfl
  · left; rw [h]; norm_num
  · right; rw [h]; norm_num

lemma ori_comp (a : ℂ) (HAut : AutDescr a) (f g : W →ₗ[ℂ] W) (hf : IsAutW a f) (hg : IsAutW a g) :
    ori (f ∘ₗ g) = ori f * ori g := by
  obtain ⟨ε, -, hεg, hr, -⟩ := ori_eq a HAut g hg
  obtain ⟨-, -, -, -, hfI⟩ := ori_eq a HAut f hf
  have e : g (L 0) = (ε:ℂ) • L 0 + (g (L 0) - (ε:ℂ) • L 0) := by abel
  have h : (f ∘ₗ g) (L 0) (false, 0) = (ε:ℂ) * f (L 0) (false, 0) := by
    rw [LinearMap.comp_apply, e, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      hfI _ hr, add_zero, smul_eq_mul]
  show (f ∘ₗ g) (L 0) (false, 0) = ori f * ori g
  rw [h, hεg]; unfold ori; ring

lemma ori_id : ori (LinearMap.id : W →ₗ[ℂ] W) = 1 := by simp [ori, L]

lemma isAutU_comp (a : ℂ) (u : W) (f g : W →ₗ[ℂ] W) (hf : IsAutU a u f) (hg : IsAutU a u g) :
    IsAutU a u (f ∘ₗ g) :=
  ⟨isAutB_comp a (-1) f g hf.1 hg.1, fun x y => by simp only [LinearMap.comp_apply]; rw [hg.2, hf.2]⟩

lemma isAutU_inv (a : ℂ) (u : W) (f : W →ₗ[ℂ] W) (hf : IsAutU a u f) :
    ∃ g : W →ₗ[ℂ] W, IsAutU a u g ∧ (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) := by
  obtain ⟨g, hg, hgf, hfg⟩ := isAutB_inv a (-1) f hf.1
  refine ⟨g, ⟨hg, fun x y => ?_⟩, hgf, hfg⟩
  apply hf.1.2.1
  rw [hfg, hf.2, hfg, hfg]

/-- the automorphism group of `W_u(a,-1)` -/
abbrev AutU (a : ℂ) (u : W) := {f : W →ₗ[ℂ] W // IsAutU a u f}

/-- the stabilizer set `{(γ,μ) : γ ∈ H_A^+, μγ^jβ_j = β_j}` of Theorem thm:aut-classes (D) -/
abbrev Splus (A B : ℤ →₀ ℂ) := {p : ℂ × ℂ // p.1 ≠ 0 ∧ phiE 1 p.1 A = A ∧ p.2 • phiE 1 p.1 B = B}

/-- the orientation-preserving automorphisms are exactly the `σ_{1,0,γ,μ}` with `(γ,μ) ∈ Splus`. -/
theorem autPlus_equiv (a : ℂ) (HAut : AutDescr a) (A B : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d)
    (hd : 1 ≤ d) (hJ : Admissible a j0 d) (hBJ : InJ j0 d B) (hB : B ≠ 0) :
    Nonempty (Splus A B ≃ {f : AutU a (witt A + eta B) // ori f.1 = 1}) := by
  have mk : ∀ p : Splus A B, IsAutU a (witt A + eta B) (sig 1 0 p.1.1 p.1.2) ∧ ori (sig 1 0 p.1.1 p.1.2) = 1 := by
    rintro ⟨⟨γ, μ⟩, hγ, hAγ, hBγ⟩
    have hμ : μ ≠ 0 := by
      rintro rfl; apply hB; rw [← hBγ, zero_smul]
    refine ⟨⟨isAutB_sig a (-1) 1 0 γ μ (Or.inl rfl) hγ hμ (by simp), fun x y => ?_⟩, ?_⟩
    · have := (aut_classes_D_plus a 0 0 γ μ hγ (by simp) A m0 d j0 hA hd hJ B hBJ).2 ⟨hAγ, rfl, hBγ⟩ x y
      simpa [Ek_zero] using this
    · simp [ori, L, sigB]
  refine ⟨Equiv.ofBijective (fun p => ⟨⟨_, (mk p).1⟩, (mk p).2⟩) ⟨?_, ?_⟩⟩
  · rintro ⟨⟨γ, μ⟩, hp⟩ ⟨⟨γ', μ'⟩, hp'⟩ h
    have h' : sig 1 0 γ μ = sig 1 0 γ' μ' := congrArg (fun f : {f : AutU a (witt A + eta B) // ori f.1 = 1} => f.1.1) h
    have e1 := congrArg (fun F : W →ₗ[ℂ] W => F (L 1) (false, 1)) h'
    have e2 := congrArg (fun F : W →ₗ[ℂ] W => F (I 0) (true, 0)) h'
    simp [L, I, sigB] at e1 e2
    simp [e1, e2]
  · rintro ⟨⟨f, hf⟩, hori⟩
    obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, hfe⟩ := HAut f hf.1
    have hε1 : ε = 1 := by
      obtain ⟨ε', hε', hεo, -⟩ := ori_eq a HAut f hf.1
      have : ε' = ε := by
        subst hfe
        have := hεo; unfold ori at this
        rw [LinearMap.comp_apply, sig_L0' ε s γ μ hε] at this
        simp [Ek, L, br_eta_false] at this
        exact_mod_cast this.symm
      rcases hε with rfl | rfl
      · rfl
      · subst this; rw [hεo] at hori; norm_num at hori
    subst hε1
    have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by linear_combination hs)
    subst hs0
    have hprod : ∀ x y, Ek a k (sig 1 0 γ μ (dotU (witt A + eta B) x y)) =
        dotU (witt A + eta B) (Ek a k (sig 1 0 γ μ x)) (Ek a k (sig 1 0 γ μ y)) := by
      intro x y; have := hf.2 x y; rw [hfe] at this; simpa using this
    obtain ⟨hAγ, rfl, hBγ⟩ := (aut_classes_D_plus a k 0 γ μ hγ (by simp) A m0 d j0 hA hd hJ B hBJ).1 hprod
    refine ⟨⟨(γ, μ), hγ, hAγ, hBγ⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    show sig 1 0 γ μ = f
    rw [hfe]; exact LinearMap.ext fun x => by simp [Ek_zero]

/-- the orientation-reversing automorphisms, if any, form one coset of the orientation-preserving ones. -/
theorem autMinus_equiv (a : ℂ) (HAut : AutDescr a) (u : W) (f0 : AutU a u) (h0 : ¬ ori f0.1 = 1) :
    Nonempty ({f : AutU a u // ori f.1 = 1} ≃ {f : AutU a u // ¬ ori f.1 = 1}) := by
  obtain ⟨g0, hg0, hgf, hfg⟩ := isAutU_inv a u f0.1 f0.2
  have hf0 : ori f0.1 = -1 := (ori_pm a HAut f0.1 f0.2.1).resolve_left h0
  have hg0o : ori g0 = -1 := by
    have := ori_comp a HAut g0 f0.1 hg0.1 f0.2.1
    have hid : g0 ∘ₗ f0.1 = LinearMap.id := LinearMap.ext hgf
    rw [hid, ori_id, hf0] at this
    linear_combination this
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  refine ⟨{ toFun := fun f => ⟨⟨f0.1 ∘ₗ f.1.1, isAutU_comp a u _ _ f0.2 f.1.2⟩, ?_⟩
            invFun := fun h => ⟨⟨g0 ∘ₗ h.1.1, isAutU_comp a u _ _ hg0 h.1.2⟩, ?_⟩
            left_inv := ?_, right_inv := ?_ }⟩
  · rw [ori_comp a HAut _ _ f0.2.1 f.1.2.1, hf0, f.2]; norm_num
  · rw [ori_comp a HAut _ _ hg0.1 h.1.2.1, hg0o, (ori_pm a HAut _ h.1.2.1).resolve_left h.2]; norm_num
  · rintro ⟨⟨f, hf⟩, hfo⟩
    apply Subtype.ext; apply Subtype.ext; exact LinearMap.ext fun x => by simp [hgf]
  · rintro ⟨⟨f, hf⟩, hfo⟩
    apply Subtype.ext; apply Subtype.ext; exact LinearMap.ext fun x => by simp [hfg]

/-- Theorem thm:aut-classes (D): for `wid(A) ≥ 1` and `0 ≠ B ∈ ℂ[t^{±1}]_J`, the group
`Aut W_{(A,B)}(a,-1)` is finite of order `g'` or `2g'`, where
`g' = gcd(gcd(supp A), {j - j₁ : j ∈ supp B})`. -/
theorem aut_classes_D_order (a : ℂ) (HAut : AutDescr a) (A B : ℤ →₀ ℂ) (m0 d j0 : ℤ)
    (hA : HasWin A m0 d) (hd : 1 ≤ d) (hJ : Admissible a j0 d) (hBJ : InJ j0 d B) (j1 : ℤ)
    (hj1 : B j1 ≠ 0) :
    Nat.card (AutU a (witt A + eta B)) =
        ((insert (A.support.gcd id) (B.support.image (fun j => j - j1))).gcd id).natAbs ∨
      Nat.card (AutU a (witt A + eta B)) =
        2 * ((insert (A.support.gcd id) (B.support.image (fun j => j - j1))).gcd id).natAbs := by
  set G := ((insert (A.support.gcd id) (B.support.image (fun j => j - j1))).gcd id).natAbs
  have hB : B ≠ 0 := by rintro rfl; exact hj1 rfl
  have hA2 : TwoPt A := twoPt_of_win hA hd
  -- `G ≠ 0`
  have hG : G ≠ 0 := by
    have hg : A.support.gcd id ≠ 0 := by
      intro h0
      rw [Finset.gcd_eq_zero_iff] at h0
      obtain ⟨i, j, hij, hi, hj⟩ := hA2
      have := h0 i (Finsupp.mem_support_iff.2 hi); have := h0 j (Finsupp.mem_support_iff.2 hj)
      simp only [id] at *; omega
    intro h0
    rw [Int.natAbs_eq_zero, Finset.gcd_eq_zero_iff] at h0
    exact hg (h0 _ (Finset.mem_insert_self _ _))
  obtain ⟨eP⟩ := autPlus_equiv a HAut A B m0 d j0 hA hd hJ hBJ hB
  have hcP : Nat.card {f : AutU a (witt A + eta B) // ori f.1 = 1} = G := by
    rw [← Nat.card_congr eP, aut_classes_D_count A B hA2 j1 hj1]
  have finP : Finite {f : AutU a (witt A + eta B) // ori f.1 = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcP]; exact hG)
  have hsplit := Nat.card_congr (Equiv.sumCompl (fun f : AutU a (witt A + eta B) => ori f.1 = 1))
  by_cases hm : Nonempty {f : AutU a (witt A + eta B) // ¬ ori f.1 = 1}
  · obtain ⟨⟨f0, h0⟩⟩ := hm
    obtain ⟨eM⟩ := autMinus_equiv a HAut _ f0 h0
    have finM : Finite {f : AutU a (witt A + eta B) // ¬ ori f.1 = 1} := Finite.of_equiv _ eM
    right
    rw [← hsplit, Nat.card_sum, ← Nat.card_congr eM, hcP]; ring
  · left
    have : IsEmpty {f : AutU a (witt A + eta B) // ¬ ori f.1 = 1} := not_nonempty_iff.1 hm
    have h0 : Nat.card {f : AutU a (witt A + eta B) // ¬ ori f.1 = 1} = 0 := Nat.card_of_isEmpty
    rw [← hsplit, Nat.card_sum, hcP, h0, add_zero]

end Wab
