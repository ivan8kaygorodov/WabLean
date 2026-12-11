/-
  Formalization of "Transposed δ-Poisson structures on the Witt-type algebras W(a,b)"
  (Kaygorodov, Lubkov, Shiringovskiy), file `03-W(ab)-lastversion.tex`.

  Part 1 (Core): the Lie algebra W(a,b), the standard product, Lemma 2 (lem:Rw),
  Lemma 1(A) (lem:basic), the automorphisms σ_{ε,s,γ,μ}, the map ψ of Corollary cor:psi.

  Model.  The basis index `(false, n)` is `L_n`, `(true, n)` is `I_n`; an element of W(a,b)
  is a finitely supported family of complex coefficients, i.e. `W := Bool × ℤ →₀ ℂ`.
  The bracket is the bilinear map with the multiplication table (eq:bracket):
    [L_n,L_m] = (n-m) L_{n+m},  [L_n,I_m] = -(m+a+bn) I_{n+m},  [I_n,I_m] = 0.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

abbrev Idx := Bool × ℤ
/-- The underlying vector space of `W(a,b)` (and of the Witt algebra and `I`). -/
abbrev W := Idx →₀ ℂ

noncomputable def L (n : ℤ) : W := single (false, n) 1
noncomputable def I (n : ℤ) : W := single (true, n) 1

/-! ### Tactics -/

/-- Induction on a variable of `W` (or `ℤ →₀ ℂ`) for an identity that is linear in it. -/
macro "wab_ind " x:ident i:ident c:ident " => " t:tacticSeq : tactic => `(tactic|
  induction $x:ident using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 =>
      simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
        Finsupp.add_apply] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
  | single $i $c => $t)

/-- Close an identity between finite sums of `single`s by comparing coefficients. -/
macro "coef_tac" : tactic => `(tactic| (
  ext ⟨t, p⟩ <;> rcases t with _ | _ <;>
  simp [single_apply] <;> split_ifs <;>
  first | omega | (push_cast; ring1) | (subst_vars; push_cast; ring1) | (simp_all; done) | simp_all))

/-! ### The bracket -/

/-- Structure constants of `W(a,b)`. -/
noncomputable def brB (a b : ℂ) : Idx → Idx → W
  | (false, n), (false, m) => single (false, n+m) ((n:ℂ) - m)
  | (false, n), (true, m)  => single (true, n+m) (-((m:ℂ) + a + b*n))
  | (true, n), (false, m)  => single (true, n+m) ((n:ℂ) + a + b*m)
  | (true, _), (true, _)   => 0

/-- The Lie bracket of `W(a,b)`. -/
noncomputable def br (a b : ℂ) : W →ₗ[ℂ] W →ₗ[ℂ] W :=
  linearCombination ℂ (fun i => linearCombination ℂ (brB a b i))

@[simp] lemma br_single (a b : ℂ) (i j : Idx) (c d : ℂ) :
    br a b (single i c) (single j d) = (c*d) • brB a b i j := by
  simp [br, linearCombination_single, smul_smul]

/-- sanity checks of the multiplication table -/
example (a b : ℂ) (n m : ℤ) : br a b (L n) (L m) = ((n:ℂ) - m) • L (n+m) := by
  simp [L, brB]
example (a b : ℂ) (n m : ℤ) : br a b (L n) (I m) = (-((m:ℂ) + a + b*n)) • I (n+m) := by
  simp [L, I, brB]
example (a b : ℂ) (n m : ℤ) : br a b (I n) (I m) = 0 := by simp [I, brB]

theorem br_antisymm (a b : ℂ) (x y : W) : br a b x y = - br a b y x := by
  wab_ind x i c => wab_ind y j d =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [brB] <;> coef_tac

theorem br_self (a b : ℂ) (x : W) : br a b x x = 0 := by
  have h := br_antisymm a b x x
  have h2 : (2:ℂ) • br a b x x = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using h2

/-- The Jacobi identity: `W(a,b)` is a Lie algebra for all `a b : ℂ`. -/
theorem jacobi (a b : ℂ) (x y z : W) :
    br a b x (br a b y z) + br a b y (br a b z x) + br a b z (br a b x y) = 0 := by
  wab_ind x i c => wab_ind y j d => wab_ind z k e =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, l⟩ := k <;>
        simp [brB] <;> coef_tac

/-! ### Lemma 1(A): `W(a,b) ≅ W(a+k,b)` via `L_n ↦ L_n`, `I_m ↦ I_{m-k}` -/

noncomputable def shiftB (k : ℤ) : Idx → W
  | (false, n) => single (false, n) 1
  | (true, m) => single (true, m - k) 1

noncomputable def shift (k : ℤ) : W →ₗ[ℂ] W := linearCombination ℂ (shiftB k)

@[simp] lemma shift_single (k : ℤ) (i : Idx) (c : ℂ) : shift k (single i c) = c • shiftB k i := by
  simp [shift, linearCombination_single]

theorem lem_basic_A (a b : ℂ) (k : ℤ) (x y : W) :
    shift k (br a b x y) = br (a + k) b (shift k x) (shift k y) := by
  wab_ind x i c => wab_ind y j d =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [brB, shiftB] <;> coef_tac

/-! ### The standard product `L_nL_m = L_{n+m}`, `L_nI_m = I_{n+m}`, `I_nI_m = 0` -/

noncomputable def stB : Idx → Idx → W
  | (false, n), (false, m) => single (false, n+m) 1
  | (false, n), (true, m)  => single (true, n+m) 1
  | (true, n), (false, m)  => single (true, n+m) 1
  | (true, _), (true, _)   => 0

noncomputable def st : W →ₗ[ℂ] W →ₗ[ℂ] W :=
  linearCombination ℂ (fun i => linearCombination ℂ (stB i))

@[simp] lemma st_single (i j : Idx) (c d : ℂ) :
    st (single i c) (single j d) = (c*d) • stB i j := by
  simp [st, linearCombination_single, smul_smul]

theorem st_comm (x y : W) : st x y = st y x := by
  wab_ind x i c => wab_ind y j d =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [stB] <;> coef_tac

theorem st_assoc (x y z : W) : st (st x y) z = st x (st y z) := by
  wab_ind x i c => wab_ind y j d => wab_ind z k e =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, l⟩ := k <;>
        simp [stB] <;> coef_tac

theorem st_one (x : W) : st (L 0) x = x := by
  wab_ind x i c =>
      obtain ⟨_|_, n⟩ := i <;> simp [L, stB]

/-! ### Lemma 2 (lem:Rw), `b = -1` -/

/-- Lemma 2, first identity: `2w[x,y] = [wx,y] + [x,wy]`; i.e. every `R_w` is a ½-derivation. -/
theorem lem_Rw_1 (a : ℂ) (w x y : W) :
    (2:ℂ) • st w (br a (-1) x y) = br a (-1) (st w x) y + br a (-1) x (st w y) := by
  wab_ind w i c => wab_ind x j d => wab_ind y k e =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, l⟩ := k <;>
        simp [brB, stB] <;> coef_tac

/-- Polarized form of the second identity. -/
theorem lem_Rw_2_polar (a : ℂ) (w v x y : W) :
    br a (-1) (st w x) (st v y) + br a (-1) (st v x) (st w y) =
      (2:ℂ) • st (st w v) (br a (-1) x y) := by
  wab_ind w i c => wab_ind v i2 c2 => wab_ind x j d => wab_ind y k e =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, n'⟩ := i2 <;> obtain ⟨_|_, m⟩ := j <;>
        obtain ⟨_|_, l⟩ := k <;> simp [brB, stB] <;> coef_tac

/-- Lemma 2, second identity: `[wx,wy] = w²[x,y]`. -/
theorem lem_Rw_2 (a : ℂ) (w x y : W) :
    br a (-1) (st w x) (st w y) = st (st w w) (br a (-1) x y) := by
  have h := lem_Rw_2_polar a w w x y
  rw [← two_smul ℂ (br a (-1) (st w x) (st w y))] at h
  exact smul_right_injective W (two_ne_zero) h

/-- Lemma 2, third identity: `[u,wx] - w[u,x] = ([u,w] - w[u,L_0]) x`. -/
theorem lem_Rw_3 (a : ℂ) (u w x : W) :
    br a (-1) u (st w x) - st w (br a (-1) u x) =
      st (br a (-1) u w - st w (br a (-1) u (L 0))) x := by
  wab_ind u i c => wab_ind w j d => wab_ind x k e =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, l⟩ := k <;>
        simp [brB, stB, L] <;> coef_tac

/-- The illustrative computation in the proof of Lemma 2 (`u=t^n, w=t^iη, x=t^m`):
both sides of the third identity equal `-(i+a)·I_{n+m+i}`, NOT `-m·I_{n+m+i}` as printed. -/
theorem lem_Rw_3_example (a : ℂ) (n i m : ℤ) :
    br a (-1) (L n) (st (I i) (L m)) - st (I i) (br a (-1) (L n) (L m)) =
      (-((i:ℂ) + a)) • I (n+m+i) := by
  simp [L, I, brB, stB]; coef_tac

/-! ### The automorphisms `σ_{ε,s,γ,μ}` -/

noncomputable def sigB (ε s : ℤ) (γ μ : ℂ) : Idx → W
  | (false, n) => single (false, ε*n) ((ε:ℂ) * γ^n)
  | (true, m) => single (true, ε*m + s) (μ * γ^m)

noncomputable def sig (ε s : ℤ) (γ μ : ℂ) : W →ₗ[ℂ] W := linearCombination ℂ (sigB ε s γ μ)

@[simp] lemma sig_single (ε s : ℤ) (γ μ : ℂ) (i : Idx) (c : ℂ) :
    sig ε s γ μ (single i c) = c • sigB ε s γ μ i := by
  simp [sig, linearCombination_single]

/-- `σ_{ε,s,γ,μ}` is an endomorphism of the Lie algebra `W(a,b)` whenever `ε = ±1` and
`s + a = εa` (the condition `s = εa - a`). -/
theorem sigma_hom (a b : ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hs : (s:ℂ) + a = ε * a) (hγ : γ ≠ 0) (x y : W) :
    sig ε s γ μ (br a b x y) = br a b (sig ε s γ μ x) (sig ε s γ μ y) := by
  rcases hε with rfl | rfl
  · have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by push_cast at hs; linear_combination hs)
    subst hs0
    wab_ind x i c => wab_ind y j d =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;>
        simp [brB, sigB, zpow_add₀ hγ] <;> coef_tac
  · have ha : a = -(s:ℂ)/2 := by push_cast at hs; linear_combination hs/2
    subst ha
    wab_ind x i c => wab_ind y j d =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;>
        simp [brB, sigB, zpow_add₀ hγ] <;> coef_tac

/-- `σ` multiplies the standard product with a sign: `σ(uxy) = σ(u)σ(x)σ(y)` (`ε = ±1`). -/
theorem sigma_st3 (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (u x y : W) :
    sig ε s γ μ (st u (st x y)) =
      st (sig ε s γ μ u) (st (sig ε s γ μ x) (sig ε s γ μ y)) := by
  wab_ind u i c => wab_ind x j d => wab_ind y k e =>
      rcases hε with rfl | rfl <;>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, l⟩ := k <;>
        simp [stB, sigB, zpow_add₀ hγ] <;> coef_tac

/-! ### Corollary cor:psi: `ψ(L_n)=L_n, ψ(I_m)=(m+a)I_m` is a Lie homomorphism `W(a,0) → W(a,1)` -/

noncomputable def psiB (a : ℂ) : Idx → W
  | (false, n) => single (false, n) 1
  | (true, m) => single (true, m) ((m:ℂ) + a)

noncomputable def psi (a : ℂ) : W →ₗ[ℂ] W := linearCombination ℂ (psiB a)

@[simp] lemma psi_single (a : ℂ) (i : Idx) (c : ℂ) : psi a (single i c) = c • psiB a i := by
  simp [psi, linearCombination_single]

theorem psi_hom (a : ℂ) (x y : W) : psi a (br a 0 x y) = br a 1 (psi a x) (psi a y) := by
  wab_ind x i c => wab_ind y j d =>
      obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [brB, psiB] <;> coef_tac

/-- `ψ` is injective (hence, with its obvious inverse, bijective) when `a ∉ ℤ`. -/
theorem psi_injective (a : ℂ) (ha : ∀ m : ℤ, (m:ℂ) + a ≠ 0) : Function.Injective (psi a) := by
  intro x y hxy
  ext ⟨t, p⟩
  have h := congrArg (fun z : W => z (t, p)) hxy
  have key : ∀ z : W, psi a z (t, p) = (if t then ((p:ℂ) + a) else 1) * z (t, p) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hf, hg]; ring
    | single i c =>
      obtain ⟨_|_, n⟩ := i <;> rcases t with _ | _ <;> simp [psiB, single_apply] <;>
        split_ifs <;> simp_all <;> ring
  rw [key, key] at h
  rcases t with _ | _
  · simpa using h
  · exact mul_left_cancel₀ (ha p) (by simpa using h)

end Wab
