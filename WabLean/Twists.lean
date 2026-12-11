/-
  Part 3 (Twists and abstract lemmas):
  * Lemma lem:qaut-suff (A): the twists (T1), (T2), (T3) are quasi-automorphisms of W(a,b);
  * Proposition prop:WittQAut, "⇐";
  * Lemma lem:conj (A),(B) and Lemma lem:qaut-suff (B),(C) for an arbitrary Lie algebra;
  * the remark after Definition def:maps (δ-derivations vs quasi-derivations).
  For (T2) and (T3) (case `a ∉ ℤ`) the fractions `1/(εm+e+a)`, `1/(m+a)` are encoded by a function
  `g` with `g m * (denominator) = 1`, which determines `g` uniquely.
-/
import WabLean.Structures
import Mathlib.Algebra.Lie.Basic

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-- `(A,F)` is a quasi-automorphism (the bijectivity is irrelevant for the identity). -/
def IsQAut (a b : ℂ) (A F : W →ₗ[ℂ] W) : Prop := ∀ x y, A (br a b x y) = br a b (F x) (F y)

theorem isQAut_of_basis (a b : ℂ) (A F : W →ₗ[ℂ] W)
    (h : ∀ i j : Idx, A (brB a b i j) = br a b (F (single i 1)) (F (single j 1))) :
    IsQAut a b A F := by
  intro x y
  wab_ind x i c => wab_ind y j d =>
    have hij := h i j
    have e1 : single i c = c • single i (1:ℂ) := by simp
    have e2 : single j d = d • single j (1:ℂ) := by simp
    rw [e1, e2]; simp only [map_smul, LinearMap.smul_apply, br_single, one_mul, one_smul] at hij ⊢
    rw [hij]
    try simp [smul_smul, mul_comm]

/-- Twist (T1): `Θ(L_n)=λεγ^nL_{εn+k}`, `Θ(I_m)=λμγ^mI_{εm+r}` with `r = s-bk`. -/
noncomputable def T1 (lam γ μ : ℂ) (ε k r : ℤ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, ε*n + k) (lam * ε * γ^n)
  | (true, m) => single (true, ε*m + r) (lam * μ * γ^m)
/-- `Θ'(L_n)=λ²εγ^nL_{εn+2k}`, `Θ'(I_m)=λ²μγ^mI_{εm+s+(1-b)k}`. -/
noncomputable def T1' (lam γ μ : ℂ) (ε k r : ℤ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, ε*n + 2*k) (lam^2 * ε * γ^n)
  | (true, m) => single (true, ε*m + r + k) (lam^2 * μ * γ^m)

/-- Lemma lem:qaut-suff (A), twist (T1), any `b`: the condition is `r + bk + a = εa`
(i.e. `r = s - bk` with `s = εa - a`). -/
theorem twist_T1 (a b lam γ μ : ℂ) (ε k r : ℤ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (h : (r:ℂ) + b * k + a = ε * a) : IsQAut a b (T1' lam γ μ ε k r) (T1 lam γ μ ε k r) := by
  apply isQAut_of_basis
  rcases hε with rfl | rfl <;> rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [T1, T1', brB, zpow_add₀ hγ] <;>
    (ext ⟨t, p⟩; rcases t with _ | _ <;> simp [single_apply] <;> split_ifs <;>
      first
      | omega
      | (push_cast; ring1)
      | (subst_vars; push_cast at h ⊢
         first
         | linear_combination (lam^2 * μ * γ^n * γ^m) * h
         | linear_combination (-(lam^2 * μ * γ^n * γ^m)) * h)
      | (simp_all; done))

/-- Twist (T2), `b = 0`, `a ∉ ℤ`; `g m = 1/(εm+e+a)`. -/
noncomputable def T2 (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, ε*n + k) (lam * ε * γ^n)
  | (true, m) => single (true, ε*m + e) (((m:ℂ) + a) * g m * μ * γ^m)
noncomputable def T2' (lam γ μ : ℂ) (ε k e : ℤ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, ε*n + 2*k) (lam^2 * ε * γ^n)
  | (true, m) => single (true, ε*m + k + e) (lam * ε * μ * γ^m)

theorem twist_T2 (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hg : ∀ m : ℤ, g m * (((ε*m + e : ℤ) : ℂ) + a) = 1) :
    IsQAut a 0 (T2' lam γ μ ε k e) (T2 a lam γ μ ε k e g) := by
  apply isQAut_of_basis
  rcases hε with rfl | rfl <;> rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [T2, T2', brB, zpow_add₀ hγ] <;>
    (ext ⟨t, p⟩; rcases t with _ | _ <;> simp [single_apply] <;> split_ifs <;>
      first
      | omega
      | (push_cast; ring1)
      | (subst_vars
         have h1 := hg m; have h2 := hg n; push_cast at h1 h2 ⊢
         first
         | linear_combination (lam * μ * γ^n * γ^m * ((m:ℂ) + a)) * h1
         | linear_combination (-(lam * μ * γ^n * γ^m * ((m:ℂ) + a))) * h1
         | linear_combination (lam * μ * γ^n * γ^m * ((n:ℂ) + a)) * h2
         | linear_combination (-(lam * μ * γ^n * γ^m * ((n:ℂ) + a))) * h2)
      | (simp_all; done))

/-- Twist (T3), `b = 1`, `a ∉ ℤ`; `g m = 1/(m+a)`. -/
noncomputable def T3 (γ μ lam : ℂ) (ε k e : ℤ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, ε*n + k) (lam * ε * γ^n)
  | (true, m) => single (true, ε*m + e) (μ * γ^m)
noncomputable def T3' (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, ε*n + 2*k) (lam^2 * ε * γ^n)
  | (true, m) => single (true, ε*m + k + e) (((ε:ℂ)*m + k + e + a) * g m * lam * ε * μ * γ^m)

theorem twist_T3 (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hg : ∀ m : ℤ, g m * ((m:ℂ) + a) = 1) :
    IsQAut a 1 (T3' a lam γ μ ε k e g) (T3 γ μ lam ε k e) := by
  apply isQAut_of_basis
  rcases hε with rfl | rfl <;> rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [T3, T3', brB, zpow_add₀ hγ] <;>
    (ext ⟨t, p⟩; rcases t with _ | _ <;> simp [single_apply] <;> split_ifs <;>
      first
      | omega
      | (push_cast; ring1)
      | (subst_vars
         have h1 := hg (n+m); push_cast at h1 ⊢
         first
         | linear_combination (lam * μ * γ^n * γ^m * ((n:ℂ) + m + k + e + a)) * h1
         | linear_combination (-(lam * μ * γ^n * γ^m * ((n:ℂ) + m + k + e + a))) * h1
         | linear_combination (lam * μ * γ^n * γ^m * (-(n:ℂ) - m + k + e + a)) * h1
         | linear_combination (-(lam * μ * γ^n * γ^m * (-(n:ℂ) - m + k + e + a))) * h1)
      | (simp_all; done))

end Wab

/-! ### Abstract lemmas for an arbitrary Lie algebra -/

namespace WabAbstract

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `(D,F)` is a quasi-derivation. -/
def IsQDer (D F : L → L) : Prop := ∀ x y, D ⁅x, y⁆ = ⁅F x, y⁆ + ⁅x, F y⁆
/-- `(A,F)` is a quasi-automorphism (`A`, `F` bijective linear). -/
def IsQAut (A F : L ≃ₗ[R] L) : Prop := ∀ x y, A ⁅x, y⁆ = ⁅F x, F y⁆

/-- Lemma lem:conj (A), first part: `(A⁻¹, F⁻¹)` is a quasi-automorphism. -/
theorem conj_inv (A F : L ≃ₗ[R] L) (h : IsQAut A F) : IsQAut A.symm F.symm := by
  intro x y
  apply A.injective
  rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Lemma lem:conj (A), second part: `(A D A⁻¹, F G F⁻¹)` is a quasi-derivation. -/
theorem conj_qder (A F : L ≃ₗ[R] L) (h : IsQAut A F) (D G : L → L) (hDG : IsQDer D G) :
    IsQDer (A ∘ D ∘ A.symm) (F ∘ G ∘ F.symm) := by
  intro x y
  obtain ⟨x0, rfl⟩ := F.surjective x
  obtain ⟨y0, rfl⟩ := F.surjective y
  have e : A.symm ⁅F x0, F y0⁆ = ⁅x0, y0⁆ := by rw [← h, LinearEquiv.symm_apply_apply]
  simp only [Function.comp, LinearEquiv.symm_apply_apply, e]
  rw [hDG, map_add, h, h]

/-- Lemma lem:conj (B): with `H = F A⁻¹`, `(ad u ∘ H, H ∘ ad u)` is a quasi-derivation. -/
theorem conj_ad (A F : L ≃ₗ[R] L) (h : IsQAut A F) (u : L) :
    IsQDer (fun z => ⁅u, F (A.symm z)⁆) (fun z => F (A.symm ⁅u, z⁆)) := by
  intro x y
  obtain ⟨u0, rfl⟩ := F.surjective u
  obtain ⟨x0, rfl⟩ := F.surjective x
  obtain ⟨y0, rfl⟩ := F.surjective y
  have e : ∀ p q : L, A.symm ⁅F p, F q⁆ = ⁅p, q⁆ := fun p q => by
    rw [← h, LinearEquiv.symm_apply_apply]
  simp only [e]
  rw [← h, ← h, ← h, ← map_add, leibniz_lie]

/-- Lemma lem:qaut-suff (B) (abstract form): if `(N',N)` is a quasi-derivation and
`⁅N x, N y⁆ = 0`, then `(id+N', id+N)` satisfies the quasi-automorphism identity. -/
theorem qaut_id_add (N' N : L → L) (hq : IsQDer N' N) (h0 : ∀ x y, ⁅N x, N y⁆ = 0) (x y : L) :
    ⁅x, y⁆ + N' ⁅x, y⁆ = ⁅x + N x, y + N y⁆ := by
  rw [hq, add_lie, lie_add, lie_add, h0]; abel

/-- Lemma lem:qaut-suff (C): composition of quasi-automorphisms. -/
theorem qaut_comp (A1 F1 A2 F2 : L ≃ₗ[R] L) (h1 : IsQAut A1 F1) (h2 : IsQAut A2 F2) :
    IsQAut (A2.trans A1) (F2.trans F1) := by
  intro x y; simp only [LinearEquiv.trans_apply]; rw [h2, h1]

/-- Remark after Definition def:maps: for `δ ≠ 0`, `φ` is a δ-derivation iff
`(δ⁻¹φ, φ)` is a quasi-derivation. -/
theorem delta_iff {K : Type*} [Field K] [LieAlgebra K L] (δ : K) (hδ : δ ≠ 0) (φ : L → L) :
    (∀ x y, φ ⁅x, y⁆ = δ • (⁅φ x, y⁆ + ⁅x, φ y⁆)) ↔ IsQDer (fun z => δ⁻¹ • φ z) φ := by
  constructor
  · intro h x y; simp only; rw [h, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  · intro h x y
    have := h x y; simp only at this
    rw [← this, smul_smul, mul_inv_cancel₀ hδ, one_smul]

end WabAbstract
