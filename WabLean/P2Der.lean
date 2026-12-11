/-
  PART 2, §4 (Derivations and related maps).
  * Theorem thm:TPQDer, case b = -1: the defect identity with c_d and the criterion;
    the quasi-derivations (d+2R_w, d+R_w) of W_u(a,-1).
  * Theorem thm:TPQDer (A) for all b ≠ 1 (with the components O, Ξ, q₀(w_Ξ)) and (B) for ⋆_B,
    as "defect = -(coefficient)·xy" identities together with the "iff".
  * Theorem thm:TPQDer (C) (structures ∘_w): the abstract criterion.
  * Corollary cor:TPdelta (B)-(E), "⇐".
  Notation: `witt P` is the Witt part `P`, `eta Q` is `Qη`; `Dfull a` acts by
  `L_n ↦ n L_n`, `I_m ↦ (m+a) I_m`, i.e. `Dfull(P + Qη) = D_0(P) + D_a(Q)η`.
-/
import WabLean.Structures

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-- induction macro with scalars pushed out of the bilinear maps -/
macro "wind " x:ident i:ident c:ident " => " t:tacticSeq : tactic => `(tactic|
  induction $x:ident using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 =>
      simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, smul_add,
        map_smul, LinearMap.smul_apply, map_neg, LinearMap.neg_apply, neg_add, smul_sub,
        Finsupp.add_apply, LinearMap.comp_apply] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
  | single $i $c => $t)

noncomputable def witt : (ℤ →₀ ℂ) →ₗ[ℂ] W := Finsupp.lmapDomain ℂ ℂ (fun j => (false, j))
@[simp] lemma witt_single (j : ℤ) (c : ℂ) : witt (single j c) = single (false, j) c := by
  simp [witt]

noncomputable def DfullB (a : ℂ) : Idx → W
  | (false, n) => single (false, n) (n:ℂ)
  | (true, m) => single (true, m) ((m:ℂ) + a)
noncomputable def Dfull (a : ℂ) : W →ₗ[ℂ] W := linearCombination ℂ (DfullB a)
@[simp] lemma Dfull_single (a : ℂ) (i : Idx) (c : ℂ) : Dfull a (single i c) = c • DfullB a i := by
  simp [Dfull, linearCombination_single]

@[simp] lemma DI_L (n : ℤ) (c : ℂ) : DI (single (false, n) c) = 0 := by simp [DI]
@[simp] lemma DI_I (n : ℤ) (c : ℂ) : DI (single (true, n) c) = single (true, n) c := by simp [DI]

/-! ### Case `b = -1` -/

/-- `c_d`-formula: `[z,u] - 2u[z,L_0] = -Dfull(zu)`, i.e. in the paper's notation
`[z,u] - 2u[z,L_0] = -D_0(pA) - D_a(pB+kA)η` for `z = p + kη`, `u = A + Bη`. -/
theorem cd_formula (a : ℂ) (z u : W) :
    br a (-1) z u - (2:ℂ) • st u (br a (-1) z (L 0)) = - Dfull a (st z u) := by
  wind z i c => wind u j d =>
    obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [brB, stB, L, DfullB] <;> coef_tac

/-- "applying twice the third identity of Lemma 2":
`[z,uxy] - [z,x]uy - ux[z,y] = ([z,u] - 2u[z,L_0])xy`. -/
theorem defect_ad (a : ℂ) (z u x y : W) :
    br a (-1) z (st u (st x y)) - st u (st (br a (-1) z x) y) - st u (st x (br a (-1) z y)) =
      st (br a (-1) z u) (st x y) - (2:ℂ) • st (st u (br a (-1) z (L 0))) (st x y) := by
  wind z i c => wind u j d => wind x k e => wind y l f =>
    obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, p⟩ := k <;>
      obtain ⟨_|_, q⟩ := l <;> simp [brB, stB, L] <;> coef_tac

/-- `D_I` is a derivation of the standard product. -/
theorem DI_st (x y : W) : DI (st x y) = st (DI x) y + st x (DI y) := by
  wind x i c => wind y j d =>
    obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [stB] <;> coef_tac

/-- The defect of `d = ad z + νD_I` on `·_u` equals `c_d·xy` with
`c_d = [z,u] - 2u[z,L_0] + νD_I(u) = -Dfull(zu) + νD_I(u)`. -/
theorem defect_d (a ν : ℂ) (z u x y : W) :
    (br a (-1) z + ν • DI) (dotU u x y) - dotU u ((br a (-1) z + ν • DI) x) y -
        dotU u x ((br a (-1) z + ν • DI) y) =
      st (ν • DI u - Dfull a (st z u)) (st x y) := by
  have h1 := defect_ad a z u x y
  have h2 : DI (st u (st x y)) - st u (st (DI x) y) - st u (st x (DI y)) = st (DI u) (st x y) := by
    rw [DI_st, DI_st]; simp only [map_add, LinearMap.add_apply]; abel
  have h3 := congrArg (fun v => st v (st x y)) (cd_formula a z u)
  simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.neg_apply] at h3
  simp only [dotU_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    map_sub, LinearMap.sub_apply]
  linear_combination (norm := module) h1 + ν • h2 + h3

/-- Theorem thm:TPQDer (A), `b = -1`: `ad z + νD_I` is a derivation of `W_u(a,-1)` iff
`c_d = 0`, i.e. iff `Dfull(zu) = ν D_I(u)`; in the paper's notation (`z = p+kη`, `u = A+Bη`)
iff `D_0(pA) = 0` and `D_a(pB+kA) = νB`. -/
theorem der_dotU_iff (a ν : ℂ) (z u : W) :
    (∀ x y, (br a (-1) z + ν • DI) (dotU u x y) =
        dotU u ((br a (-1) z + ν • DI) x) y + dotU u x ((br a (-1) z + ν • DI) y)) ↔
      Dfull a (st z u) = ν • DI u := by
  constructor
  · intro h
    have k := defect_d a ν z u (L 0) (L 0)
    rw [h, st_one, st_comm, st_one] at k
    have : ν • DI u - Dfull a (st z u) = 0 := by rw [← k]; abel
    exact (sub_eq_zero.1 this).symm
  · intro h x y
    have k := defect_d a ν z u x y
    rw [h, sub_self, map_zero, LinearMap.zero_apply] at k
    rw [← sub_eq_zero, ← k]; abel

/-- `(2R_w, R_w)` is a quasi-derivation of `·_u`: `2w(uxy) = (wx)uy + xu(wy)`.
Hence (given Theorem thm:LieQDer(A)) the quasi-derivations of `W_u(a,-1)` are the pairs
`(d+2R_w, d+R_w)` with `d ∈ Der W_u(a,-1)`. -/
theorem qder_Rw_dotU (u w x y : W) :
    (2:ℂ) • st w (dotU u x y) = dotU u (st w x) y + dotU u x (st w y) := by
  simp only [dotU_apply]
  have e1 : st u (st (st w x) y) = st w (st u (st x y)) := by rw [st_assoc, st_left_comm u w]
  have e2 : st u (st x (st w y)) = st w (st u (st x y)) := by
    rw [st_left_comm x w y, st_left_comm u w]
  rw [e1, e2, two_smul]

theorem qder_dotU_iff (u : W) (d : W →ₗ[ℂ] W) (w : W) :
    (∀ x y, (d + (2:ℂ) • st w) (dotU u x y) =
        dotU u ((d + st w) x) y + dotU u x ((d + st w) y)) ↔
      (∀ x y, d (dotU u x y) = dotU u (d x) y + dotU u x (d y)) := by
  have hw := qder_Rw_dotU u w
  constructor
  · intro h x y
    have := h x y; have := hw x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, LinearMap.add_apply] at *
    linear_combination (norm := module) (h x y) - hw x y
  · intro h x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, LinearMap.add_apply]
    linear_combination (norm := module) h x y + hw x y

/-! ### Theorem thm:TPQDer (A), `b ≠ 1`, structures `·_B` -/

/-- `x ·_B y` vanishes as soon as one factor lies in `I`. -/
lemma dotB_I_left (B : ℤ →₀ ℂ) (x y : W) : st (eta B) (st (DI x) y) = 0 := by
  wind B i c => wind x j d => wind y k e =>
    obtain ⟨_|_, n⟩ := j <;> obtain ⟨_|_, m⟩ := k <;> simp [stB]

lemma dotB_in_I (B : ℤ →₀ ℂ) (x y : W) : DI (st (eta B) (st x y)) = st (eta B) (st x y) := by
  wind B i c => wind x j d => wind y k e =>
    obtain ⟨_|_, n⟩ := j <;> obtain ⟨_|_, m⟩ := k <;> simp [stB]

/-- contribution of `ad p` (`p` a Witt element) to the defect on `·_B`. -/
theorem defectB_adp (a b : ℂ) (p B : ℤ →₀ ℂ) (x y : W) :
    br a b (witt p) (st (eta B) (st x y)) - st (eta B) (st (br a b (witt p) x) y) -
        st (eta B) (st x (br a b (witt p) y)) =
      - st (st (witt p) (Da a (eta B)) + (b + 2) • st (Dfull a (witt p)) (eta B)) (st x y) := by
  wind p i c => wind B j d => wind x k e => wind y l f =>
    obtain ⟨_|_, m⟩ := k <;> obtain ⟨_|_, q⟩ := l <;> simp [brB, stB, DaB, DfullB] <;> coef_tac

/-- contribution of `ad(kη)`: zero. -/
theorem defectB_adk (a b : ℂ) (k B : ℤ →₀ ℂ) (x y : W) :
    br a b (eta k) (st (eta B) (st x y)) - st (eta B) (st (br a b (eta k) x) y) -
        st (eta B) (st x (br a b (eta k) y)) = 0 := by
  wind k i c => wind B j d => wind x l e => wind y m f =>
    obtain ⟨_|_, n⟩ := l <;> obtain ⟨_|_, q⟩ := m <;> simp [brB, stB]

/-- contribution of `(T_v, R'_v)` (`v` a Laurent polynomial): `-(1+b)vB·xy`.
`R'_v = R_v` on the Witt part and `-bR_v` on `I`; `T_v = 2R_v` on the Witt part and
`(1-b)R_v` on `I`. -/
noncomputable def Rpr (b : ℂ) (v : ℤ →₀ ℂ) : W →ₗ[ℂ] W :=
  st (witt v) ∘ₗ (LinearMap.id - DI) - b • (st (witt v) ∘ₗ DI)
noncomputable def Tvv (b : ℂ) (v : ℤ →₀ ℂ) : W →ₗ[ℂ] W :=
  (2:ℂ) • (st (witt v) ∘ₗ (LinearMap.id - DI)) + (1 - b) • (st (witt v) ∘ₗ DI)

theorem defectB_T (b : ℂ) (v B : ℤ →₀ ℂ) (x y : W) :
    Tvv b v (st (eta B) (st x y)) - st (eta B) (st (Rpr b v x) y) -
        st (eta B) (st x (Rpr b v y)) =
      - st ((1 + b) • st (witt v) (eta B)) (st x y) := by
  simp only [Tvv, Rpr, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply]
  wind v i c => wind B j d => wind x k e => wind y l f =>
    obtain ⟨_|_, m⟩ := k <;> obtain ⟨_|_, q⟩ := l <;> simp [stB, DI] <;> coef_tac



lemma stK_DI (K : ℤ →₀ ℂ) (z : W) : st (eta K) (DI z) = 0 := by
  wind K i c => wind z j d => obtain ⟨_|_, n⟩ := j <;> simp [stB]

lemma DI_stK (K : ℤ →₀ ℂ) (z : W) : DI (st (eta K) z) = st (eta K) z := by
  wind K i c => wind z j d => obtain ⟨_|_, n⟩ := j <;> simp [stB]

lemma DI_eta (B : ℤ →₀ ℂ) : DI (eta B) = eta B := by
  wind B i c => simp

/-- The coefficient `(pD_a(B) + (b+2)D_0(p)B - (ν - (1+b)v + w_Ξ)B)η` of Theorem thm:TPQDer (A). -/
noncomputable def coefA (a b ν : ℂ) (p v wΞ B : ℤ →₀ ℂ) : W :=
  st (witt p) (Da a (eta B)) + (b + 2) • st (Dfull a (witt p)) (eta B)
    - ν • eta B + (1 + b) • st (witt v) (eta B) - st (witt wΞ) (eta B)

/-- Theorem thm:TPQDer (A), `b ≠ 1`: defect identity for a quasi-derivation in the form
(eq:qder-form): `D = d + T_v + (1-b)R_{Kη} + Ξ'`, `F = d + R'_v + R_{Kη} + Ξ`,
`d = ad(p+kη) + νD_I + O`, where `O` kills `I` and takes values in `I`, `Ξ` takes values in `I`,
and `Ξ'` acts on `I` as multiplication by `w_Ξ` (component `q₀(w_Ξ)`; `w_Ξ = 0` if there is none):
`D(x·_By) - F(x)·_By - x·_BF(y) = -(coefficient)·xy`. -/
theorem TPQDer_A_defect (a b ν : ℂ) (p k v K wΞ B : ℤ →₀ ℂ) (O Ξ' Ξ : W →ₗ[ℂ] W)
    (hO1 : ∀ x, O (DI x) = 0) (hO2 : ∀ x, DI (O x) = O x) (hΞ : ∀ x, DI (Ξ x) = Ξ x)
    (hΞ' : ∀ x, Ξ' (DI x) = st (witt wΞ) (DI x)) (x y : W) :
    (br a b (witt p + eta k) + ν • DI + O + Tvv b v + (1 - b) • st (eta K) + Ξ') (dotB B x y)
      - dotB B ((br a b (witt p + eta k) + ν • DI + O + Rpr b v + st (eta K) + Ξ) x) y
      - dotB B x ((br a b (witt p + eta k) + ν • DI + O + Rpr b v + st (eta K) + Ξ) y) =
      - st (coefA a b ν p v wΞ B) (st x y) := by
  have hI := dotB_in_I B x y
  have v1 : ∀ z w, st (eta B) (st (DI z) w) = 0 := fun z w => dotB_I_left B z w
  have v1' : ∀ z w, st (eta B) (st w (DI z)) = 0 := fun z w => by rw [st_comm w]; exact v1 z w
  have hOz : ∀ z, O z = DI (O z) := fun z => (hO2 z).symm
  have hΞz : ∀ z, Ξ z = DI (Ξ z) := fun z => (hΞ z).symm
  have hKz : ∀ z, st (eta K) z = DI (st (eta K) z) := fun z => (DI_stK K z).symm
  have eD : (br a b (witt p + eta k) + ν • DI + O + Tvv b v + (1 - b) • st (eta K) + Ξ')
      (st (eta B) (st x y)) = br a b (witt p) (st (eta B) (st x y)) + br a b (eta k) (st (eta B) (st x y))
        + ν • st (eta B) (st x y) + Tvv b v (st (eta B) (st x y)) + st (witt wΞ) (st (eta B) (st x y)) := by
    have e1 : O (st (eta B) (st x y)) = 0 := by rw [← hI, hO1]
    have e2 : st (eta K) (st (eta B) (st x y)) = 0 := by rw [← hI, stK_DI]
    have e3 : Ξ' (st (eta B) (st x y)) = st (witt wΞ) (st (eta B) (st x y)) := by rw [← hI, hΞ']
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, e1, e2, e3, hI, smul_zero, add_zero]
  have eF : ∀ z w, st (eta B) (st ((br a b (witt p + eta k) + ν • DI + O + Rpr b v + st (eta K) + Ξ) z) w) =
      st (eta B) (st (br a b (witt p) z) w) + st (eta B) (st (br a b (eta k) z) w) +
        st (eta B) (st (Rpr b v z) w) := by
    intro z w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    rw [hOz z, hΞz z, hKz z, v1, v1, v1, v1]; simp
  have eF' : ∀ z w, st (eta B) (st w ((br a b (witt p + eta k) + ν • DI + O + Rpr b v + st (eta K) + Ξ) z)) =
      st (eta B) (st w (br a b (witt p) z)) + st (eta B) (st w (br a b (eta k) z)) +
        st (eta B) (st w (Rpr b v z)) := by
    intro z w; rw [st_comm w, st_comm w, st_comm w, st_comm w]; exact eF z w
  simp only [dotB_apply]
  rw [eD, eF x y, eF' y x]
  have h1 := defectB_adp a b p B x y
  have h2 := defectB_adk a b k B x y
  have h3 := defectB_T b v B x y
  have h4 : st (witt wΞ) (st (eta B) (st x y)) = st (st (witt wΞ) (eta B)) (st x y) :=
    (st_assoc _ _ _).symm
  simp only [coefA, map_add, map_sub, map_smul, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply] at h1 h3 ⊢
  linear_combination (norm := module) h1 + h2 + h3 + h4

/-- Theorem thm:TPQDer (A), the criterion: `(D,F)` is a quasi-derivation of `(W(a,b),·_B)`
iff the coefficient vanishes. -/
theorem TPQDer_A_iff (a b ν : ℂ) (p k v K wΞ B : ℤ →₀ ℂ) (O Ξ' Ξ : W →ₗ[ℂ] W)
    (hO1 : ∀ x, O (DI x) = 0) (hO2 : ∀ x, DI (O x) = O x) (hΞ : ∀ x, DI (Ξ x) = Ξ x)
    (hΞ' : ∀ x, Ξ' (DI x) = st (witt wΞ) (DI x)) :
    (∀ x y, (br a b (witt p + eta k) + ν • DI + O + Tvv b v + (1 - b) • st (eta K) + Ξ') (dotB B x y)
      = dotB B ((br a b (witt p + eta k) + ν • DI + O + Rpr b v + st (eta K) + Ξ) x) y
      + dotB B x ((br a b (witt p + eta k) + ν • DI + O + Rpr b v + st (eta K) + Ξ) y)) ↔
    coefA a b ν p v wΞ B = 0 := by
  have key := TPQDer_A_defect a b ν p k v K wΞ B O Ξ' Ξ hO1 hO2 hΞ hΞ'
  constructor
  · intro h
    have k0 := key (L 0) (L 0)
    rw [h, st_one, st_comm, st_one] at k0
    have : -coefA a b ν p v wΞ B = 0 := by rw [← k0]; abel
    simpa using this
  · intro h x y
    have k0 := key x y
    rw [h, map_zero, LinearMap.zero_apply, neg_zero, sub_sub, sub_eq_zero] at k0
    exact k0

/-! ### Theorem thm:TPQDer (C): structures `∘_w` (abstract criterion) -/

/-- Theorem thm:TPQDer (C), first part: `(D,F)` satisfies the quasi-derivation identity for
`x ∘_w y = ε(x)ε(y)w` (with `w ≠ 0`, `ε ≠ 0`) iff `ε∘F = κε` and `D(w) = 2κw` for some `κ`. -/
theorem circ_qder_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (ε : V →ₗ[ℂ] ℂ)
    (hε : ∃ x0, ε x0 ≠ 0) (w : V) (hw : w ≠ 0) (D F : V →ₗ[ℂ] V) :
    (∀ x y, D ((ε x * ε y) • w) = (ε (F x) * ε y) • w + (ε x * ε (F y)) • w) ↔
      ∃ κ : ℂ, (∀ x, ε (F x) = κ * ε x) ∧ D w = (2 * κ) • w := by
  obtain ⟨x1, hx1⟩ := hε
  set x0 := (ε x1)⁻¹ • x1
  have h0 : ε x0 = 1 := by simp [x0, inv_mul_cancel₀ hx1]
  constructor
  · intro h
    refine ⟨ε (F x0), fun x => ?_, ?_⟩
    · set x' := x - ε x • x0
      have hx' : ε x' = 0 := by simp [x', h0]
      have := h x' x0
      rw [hx', zero_mul, zero_smul, map_zero, zero_mul, zero_smul, add_zero, h0, mul_one] at this
      have hF : ε (F x') = 0 := by
        by_contra hc; exact hw (by simpa [hc] using (smul_eq_zero.1 this.symm).resolve_left hc)
      simp only [x', map_sub, map_smul, smul_eq_mul] at hF
      linear_combination hF
    · have := h x0 x0
      rw [h0, mul_one, one_mul, one_smul] at this
      rw [this, ← add_smul]; ring_nf
  · rintro ⟨κ, hF, hD⟩ x y
    rw [map_smul, hD, hF, hF, smul_smul, ← add_smul]; ring_nf

/-! ### Corollary cor:TPdelta (B)-(E), "⇐" -/

/-- (B), `b = -1`: `R_w` is a ½-derivation of `W_u(a,-1)` (both multiplications). -/
theorem TPdelta_B (a : ℂ) (u w x y : W) :
    st w (br a (-1) x y) = (1/2 : ℂ) • (br a (-1) (st w x) y + br a (-1) x (st w y)) ∧
    st w (dotU u x y) = (1/2 : ℂ) • (dotU u (st w x) y + dotU u x (st w y)) := by
  constructor
  · rw [← lem_Rw_1, smul_smul]; norm_num
  · rw [← qder_Rw_dotU, smul_smul]; norm_num

/-- (C), `b ∉ {0,±1}`: `R_{Kη}` is a `1/(1-b)`-derivation of `(W(a,b),·_B)`. -/
theorem TPdelta_C (a b : ℂ) (hb : b ≠ 1) (K B : ℤ →₀ ℂ) (x y : W) :
    st (eta K) (br a b x y) = (1/(1-b)) • (br a b (st (eta K) x) y + br a b x (st (eta K) y)) ∧
    st (eta K) (dotB B x y) = (1/(1-b)) • (dotB B (st (eta K) x) y + dotB B x (st (eta K) y)) := by
  have hb' : (1 - b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  constructor
  · have h := dotB_identity a b K (L 0) x y
    rw [st_one, st_one, st_one] at h
    rw [← h, smul_smul, one_div, inv_mul_cancel₀ hb', one_smul]
  · have e1 : st (eta K) (dotB B x y) = 0 := by rw [dotB_apply, ← dotB_in_I B x y, stK_DI]
    have e2 : dotB B (st (eta K) x) y = 0 := by
      rw [dotB_apply, ← DI_stK K x]; exact dotB_I_left B _ y
    have e3 : dotB B x (st (eta K) y) = 0 := by
      rw [dotB_apply, st_comm x, ← DI_stK K y]; exact dotB_I_left B _ x
    rw [e1, e2, e3]; simp

lemma epsA_Da (A : ℤ) (v : W) : epsA A (Da (A:ℂ) v) = 0 := by
  unfold epsA
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i c =>
    obtain ⟨_|_, n⟩ := i <;> simp [DaB, single_apply]
    split_ifs with h
    · subst h; push_cast; ring
    · simp

/-- (D), `b = 1`, `a ∈ ℤ`: `φ = ε_a(·)u` is a 0-derivation of `(W(a,1),⋆_B)`. -/
theorem TPdelta_D (A : ℤ) (B : ℤ →₀ ℂ) (u x y : W) :
    epsA A (br (A:ℂ) 1 x y) • u = 0 ∧ epsA A (starB (A:ℂ) B x y) • u = 0 := by
  refine ⟨by rw [epsA_br, zero_smul], ?_⟩
  rw [starB_apply, epsA_Da, zero_smul]

/-- (E), `b = 1`, `a ∈ ℤ`, `ε_a(w) = 0`: `φ = ε_a(·)u` is a 0-derivation of `(W(a,1),∘_w)`. -/
theorem TPdelta_E (A : ℤ) (w : W) (hw : epsA A w = 0) (u x y : W) :
    epsA A (br (A:ℂ) 1 x y) • u = 0 ∧ epsA A (circ A w x y) • u = 0 := by
  refine ⟨by rw [epsA_br, zero_smul], ?_⟩
  simp only [circ_apply, epsA] at hw ⊢
  simp [hw]

lemma st_I_false (z v : W) (N : ℤ) : (st z (DI v)) (false, N) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single j d => obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp [stB, single_apply]

lemma DI_Da (a : ℂ) (v : W) : DI (Da a v) = Da a v := by
  wind v i c => obtain ⟨_|_, n⟩ := i <;> simp [DaB]

/-! ### Proposition prop:SB -/

/-- `L_c(p,ν)η = (pD_a(B) + cD_0(p)B - νB)η`. -/
noncomputable def Lc (a c ν : ℂ) (p B : ℤ →₀ ℂ) : W :=
  st (witt p) (Da a (eta B)) + c • st (Dfull a (witt p)) (eta B) - ν • eta B

/-- Proposition prop:SB (B), the identity `qL_c(p,ν) - pL_c(q,ν') = (c[p,q] - νq + ν'p)B`,
with `[p,q] = D_0(p)q - pD_0(q)`. -/
theorem SB_identity (a c ν ν' : ℂ) (p q B : ℤ →₀ ℂ) :
    st (witt q) (Lc a c ν p B) - st (witt p) (Lc a c ν' q B) =
      st (c • (st (Dfull a (witt p)) (witt q) - st (witt p) (Dfull a (witt q)))
        - ν • witt q + ν' • witt p) (eta B) := by
  simp only [Lc, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  have e1 : st (witt q) (st (witt p) (Da a (eta B))) = st (witt p) (st (witt q) (Da a (eta B))) :=
    st_left_comm _ _ _
  have e2 : st (witt q) (st (Dfull a (witt p)) (eta B)) = st (st (Dfull a (witt p)) (witt q)) (eta B) := by
    rw [st_assoc, st_left_comm]
  have e3 : st (witt p) (st (Dfull a (witt q)) (eta B)) = st (st (witt p) (Dfull a (witt q))) (eta B) :=
    (st_assoc _ _ _).symm
  rw [e1, e2, e3]; module

/-- Proposition prop:SB (A): for `B = βt^j` (`β ≠ 0`), `(p,ν) ∈ S_B^{(c)}` iff
`ν = (j+a)p_0` and `(j+a+ce)p_e = 0` for `e ≠ 0`. -/
theorem SB_A (a c ν β : ℂ) (hβ : β ≠ 0) (j : ℤ) (p : ℤ →₀ ℂ) :
    Lc a c ν p (single j β) = 0 ↔
      (ν = ((j:ℂ) + a) * p 0 ∧ ∀ e : ℤ, e ≠ 0 → (((j:ℂ) + a) + c * e) * p e = 0) := by
  have lin : ∀ N : ℤ, (st (witt p) (Da a (eta (single j β))) + c • st (Dfull a (witt p)) (eta (single j β))) (true, N) =
      β * ((((j:ℂ) + a) + c * (N - j : ℤ)) * p (N - j)) := by
    intro N
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, LinearMap.add_apply, smul_add, Finsupp.add_apply] at hf hg ⊢
      linear_combination hf + hg
    | single i x =>
      simp only [witt_single, eta_single, Da_single, Dfull_single, DaB, DfullB, map_smul,
        LinearMap.smul_apply, st_single, stB]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, single_apply, Prod.mk.injEq, true_and,
        smul_eq_mul, mul_one, Bool.false_eq_true, false_and, if_false]
      by_cases h1 : i = N - j
      · subst h1; simp only [show N - j + j = N by ring, if_true]; push_cast; ring
      · have h2 : ¬ (i + j = N) := by omega
        simp [h1, h2]
  have coef : ∀ N : ℤ, (Lc a c ν p (single j β)) (true, N) =
      β * ((((j:ℂ) + a) + c * (N - j : ℤ)) * p (N - j)) - (if N = j then ν * β else 0) := by
    intro N
    have := lin N
    simp only [Lc, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, eta_single,
      single_apply, Prod.mk.injEq, true_and, smul_eq_mul] at this ⊢
    rw [this]; split_ifs <;> first | ring1 | (exfalso; omega)
  have cL : ∀ N : ℤ, (Lc a c ν p (single j β)) (false, N) = 0 := by
    intro N
    have e1 := st_I_false (witt p) (Da a (eta (single j β))) N
    have e2 := st_I_false (Dfull a (witt p)) (eta (single j β)) N
    rw [DI_Da] at e1; rw [DI_eta] at e2
    simp only [Lc, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply]
    rw [e1, e2]; simp [single_apply]
  constructor
  · intro h
    refine ⟨?_, fun e he => ?_⟩
    · have := coef j; rw [h] at this; simp at this
      have h' : β * ((((j:ℂ) + a) * p 0) - ν) = 0 := by linear_combination -this
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hβ
      · linear_combination -h''
    · have := coef (e + j)
      rw [h, if_neg (by omega), show e + j - j = e by ring] at this
      simp only [Finsupp.coe_zero, Pi.zero_apply, sub_zero] at this
      rcases mul_eq_zero.1 this.symm with h' | h'
      · exact absurd h' hβ
      · exact h'
  · rintro ⟨hν, he⟩
    ext ⟨t, N⟩
    rcases t with _ | _
    · simp [cL]
    · rw [coef]; simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hN : N = j
      · subst hN; simp [hν]; ring
      · rw [if_neg hN, he (N - j) (by omega)]; ring


/-! ### Theorem thm:TPQDer (B): structures `⋆_B`, `b = 1` -/

lemma DI_witt (p : ℤ →₀ ℂ) : DI (witt p) = 0 := by wind p i c => simp
lemma DI_Dfull_witt (a : ℂ) (p : ℤ →₀ ℂ) : DI (Dfull a (witt p)) = 0 := by
  wind p i c => simp [DfullB]

theorem defectS_adp (a : ℂ) (p B : ℤ →₀ ℂ) (x y : W) :
    br a 1 (witt p) (Da a (st (eta B) (st x y))) - Da a (st (eta B) (st (br a 1 (witt p) x) y)) -
        Da a (st (eta B) (st x (br a 1 (witt p) y))) =
      - Da a (st (st (witt p) (Da a (eta B)) + (2:ℂ) • st (Dfull a (witt p)) (eta B)) (st x y)) := by
  wind p i c => wind B j d => wind x k e => wind y l f =>
    obtain ⟨_|_, m⟩ := k <;> obtain ⟨_|_, q⟩ := l <;> simp [brB, stB, DaB, DfullB] <;> coef_tac

theorem defectS_adk (a : ℂ) (k B : ℤ →₀ ℂ) (x y : W) :
    br a 1 (eta k) (Da a (st (eta B) (st x y))) - Da a (st (eta B) (st (br a 1 (eta k) x) y)) -
        Da a (st (eta B) (st x (br a 1 (eta k) y))) = 0 := by
  wind k i c => wind B j d => wind x l e => wind y m f =>
    obtain ⟨_|_, n⟩ := l <;> obtain ⟨_|_, q⟩ := m <;> simp [brB, stB, DaB]

theorem defectS_T (a : ℂ) (v B : ℤ →₀ ℂ) (x y : W) :
    Tvv 1 v (Da a (st (eta B) (st x y))) - Da a (st (eta B) (st (Rpr 1 v x) y)) -
        Da a (st (eta B) (st x (Rpr 1 v y))) =
      - Da a (st ((2:ℂ) • st (witt v) (eta B)) (st x y)) := by
  simp only [Tvv, Rpr, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply]
  wind v i c => wind B j d => wind x k e => wind y l f =>
    obtain ⟨_|_, m⟩ := k <;> obtain ⟨_|_, q⟩ := l <;> simp [stB, DaB] <;> coef_tac

noncomputable def coefS (a ν : ℂ) (p v wΞ B : ℤ →₀ ℂ) : W :=
  st (witt p) (Da a (eta B)) + (2:ℂ) • st (Dfull a (witt p)) (eta B)
    - ν • eta B + (2:ℂ) • st (witt v) (eta B) - st (witt wΞ) (eta B)

/-- Theorem thm:TPQDer (B): defect identity on `x ⋆_B y = D_a(BPP')η` (`b = 1`); `Ξ'` acts on
`im(D_a)η` as `D_a(X)η ↦ D_a(w_Ξ X)η` (component `q₁(w_Ξ)`; the maps (E6) vanish there). -/
theorem TPQDer_B_defect (a ν : ℂ) (p k v K wΞ B : ℤ →₀ ℂ) (O Ξ' Ξ : W →ₗ[ℂ] W)
    (hO1 : ∀ x, O (DI x) = 0) (hO2 : ∀ x, DI (O x) = O x) (hΞ : ∀ x, DI (Ξ x) = Ξ x)
    (hΞ' : ∀ x, Ξ' (Da a (DI x)) = Da a (st (witt wΞ) (DI x))) (x y : W) :
    (br a 1 (witt p + eta k) + ν • DI + O + Tvv 1 v + (1 - 1 : ℂ) • st (eta K) + Ξ') (starB a B x y)
      - starB a B ((br a 1 (witt p + eta k) + ν • DI + O + Rpr 1 v + st (eta K) + Ξ) x) y
      - starB a B x ((br a 1 (witt p + eta k) + ν • DI + O + Rpr 1 v + st (eta K) + Ξ) y) =
      - Da a (st (coefS a ν p v wΞ B) (st x y)) := by
  have hI := dotB_in_I B x y
  have v1 : ∀ z w, st (eta B) (st (DI z) w) = 0 := fun z w => dotB_I_left B z w
  have hOz : ∀ z, O z = DI (O z) := fun z => (hO2 z).symm
  have hΞz : ∀ z, Ξ z = DI (Ξ z) := fun z => (hΞ z).symm
  have hKz : ∀ z, st (eta K) z = DI (st (eta K) z) := fun z => (DI_stK K z).symm
  have hDa : DI (Da a (st (eta B) (st x y))) = Da a (st (eta B) (st x y)) := DI_Da a _
  have eD : (br a 1 (witt p + eta k) + ν • DI + O + Tvv 1 v + (1 - 1 : ℂ) • st (eta K) + Ξ')
      (Da a (st (eta B) (st x y))) = br a 1 (witt p) (Da a (st (eta B) (st x y)))
        + br a 1 (eta k) (Da a (st (eta B) (st x y))) + ν • Da a (st (eta B) (st x y))
        + Tvv 1 v (Da a (st (eta B) (st x y))) + Da a (st (witt wΞ) (st (eta B) (st x y))) := by
    have e1 : O (Da a (st (eta B) (st x y))) = 0 := by rw [← hDa, hO1]
    have e3 : Ξ' (Da a (st (eta B) (st x y))) = Da a (st (witt wΞ) (st (eta B) (st x y))) := by
      rw [← hI, hΞ']
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, e1, e3, hDa, sub_self,
      zero_smul, smul_zero, add_zero, LinearMap.zero_apply]
  have eF : ∀ z w, Da a (st (eta B) (st ((br a 1 (witt p + eta k) + ν • DI + O + Rpr 1 v + st (eta K) + Ξ) z) w)) =
      Da a (st (eta B) (st (br a 1 (witt p) z) w)) + Da a (st (eta B) (st (br a 1 (eta k) z) w)) +
        Da a (st (eta B) (st (Rpr 1 v z) w)) := by
    intro z w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    rw [hOz z, hΞz z, hKz z, v1, v1, v1, v1]; simp
  have eF' : ∀ z w, Da a (st (eta B) (st w ((br a 1 (witt p + eta k) + ν • DI + O + Rpr 1 v + st (eta K) + Ξ) z))) =
      Da a (st (eta B) (st w (br a 1 (witt p) z))) + Da a (st (eta B) (st w (br a 1 (eta k) z))) +
        Da a (st (eta B) (st w (Rpr 1 v z))) := by
    intro z w; rw [st_comm w, st_comm w, st_comm w, st_comm w]; exact eF z w
  simp only [starB_apply]
  rw [eD, eF x y, eF' y x]
  have h1 := defectS_adp a p B x y
  have h2 := defectS_adk a k B x y
  have h3 := defectS_T a v B x y
  have h4 : Da a (st (witt wΞ) (st (eta B) (st x y))) = Da a (st (st (witt wΞ) (eta B)) (st x y)) := by
    rw [st_assoc]
  simp only [coefS, map_add, map_sub, map_smul, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply] at h1 h3 h4 ⊢
  linear_combination (norm := module) h1 + h2 + h3 + h4

lemma Da_coef (a : ℂ) (C : W) (m : ℤ) : (Da a C) (true, m) = ((m:ℂ) + a) * C (true, m) := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]; ring
  | single i c =>
    obtain ⟨_|_, n⟩ := i <;> simp [DaB, single_apply]; split_ifs with h <;> simp_all; ring

lemma stL1_coef (C : W) (m : ℤ) : (st C (L 1)) (true, m + 1) = C (true, m) := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i c =>
    obtain ⟨_|_, n⟩ := i <;> simp [stB, L, single_apply]

/-- `D_a(XPP') = 0` for `PP' ∈ {1, t}` forces `X = 0` (`X ∈ I`). -/
lemma Da_inj_I (a : ℂ) (C : W) (hC : DI C = C) (h0 : Da a C = 0) (h1 : Da a (st C (L 1)) = 0) :
    C = 0 := by
  ext ⟨t, m⟩
  rcases t with _ | _
  · rw [← hC]; simp only [Finsupp.coe_zero, Pi.zero_apply]
    exact st_I_false (L 0) C m ▸ (by rw [st_one])
  · have e0 := congrArg (fun z : W => z (true, m)) h0
    have e1 := congrArg (fun z : W => z (true, m + 1)) h1
    simp only [Da_coef, stL1_coef, Finsupp.coe_zero, Pi.zero_apply] at e0 e1
    push_cast at e1
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linear_combination e1 - e0

lemma coefS_in_I (a ν : ℂ) (p v wΞ B : ℤ →₀ ℂ) : DI (coefS a ν p v wΞ B) = coefS a ν p v wΞ B := by
  simp only [coefS, map_add, map_sub, map_smul, DI_st, DI_witt, DI_Dfull_witt, DI_Da, DI_eta,
    map_zero, LinearMap.zero_apply, zero_add]

/-- Theorem thm:TPQDer (B), the criterion. -/
theorem TPQDer_B_iff (a ν : ℂ) (p k v K wΞ B : ℤ →₀ ℂ) (O Ξ' Ξ : W →ₗ[ℂ] W)
    (hO1 : ∀ x, O (DI x) = 0) (hO2 : ∀ x, DI (O x) = O x) (hΞ : ∀ x, DI (Ξ x) = Ξ x)
    (hΞ' : ∀ x, Ξ' (Da a (DI x)) = Da a (st (witt wΞ) (DI x))) :
    (∀ x y, (br a 1 (witt p + eta k) + ν • DI + O + Tvv 1 v + (1 - 1 : ℂ) • st (eta K) + Ξ') (starB a B x y)
      = starB a B ((br a 1 (witt p + eta k) + ν • DI + O + Rpr 1 v + st (eta K) + Ξ) x) y
      + starB a B x ((br a 1 (witt p + eta k) + ν • DI + O + Rpr 1 v + st (eta K) + Ξ) y)) ↔
    coefS a ν p v wΞ B = 0 := by
  have key := TPQDer_B_defect a ν p k v K wΞ B O Ξ' Ξ hO1 hO2 hΞ hΞ'
  constructor
  · intro h
    have k0 := key (L 0) (L 0)
    have k1 := key (L 0) (L 1)
    rw [h, st_one, st_comm, st_one] at k0
    rw [h, st_one] at k1
    apply Da_inj_I a _ (coefS_in_I a ν p v wΞ B)
    · have : -Da a (coefS a ν p v wΞ B) = 0 := by rw [← k0]; abel
      simpa using this
    · have : -Da a (st (coefS a ν p v wΞ B) (L 1)) = 0 := by rw [← k1]; abel
      simpa using this
  · intro h x y
    have k0 := key x y
    rw [h, map_zero, LinearMap.zero_apply, map_zero, neg_zero, sub_sub, sub_eq_zero] at k0
    exact k0

/-! ### Theorem thm:der-classes (B), `b = -1`, `u = Bη` -/

lemma Dfull_dotB0 (a : ℂ) (p B : ℤ →₀ ℂ) :
    Dfull a (st (witt p) (eta B)) = st (witt p) (Da a (eta B)) + st (Dfull a (witt p)) (eta B) := by
  wind p i c => wind B l e => simp [stB, DaB, DfullB] <;> coef_tac

lemma st_eta_eta (k B : ℤ →₀ ℂ) : st (eta k) (eta B) = 0 := by
  wind k i c => wind B l e => simp [stB]

lemma Dfull_dotB (a : ℂ) (p k B : ℤ →₀ ℂ) :
    Dfull a (st (witt p + eta k) (eta B)) = st (witt p) (Da a (eta B)) + st (Dfull a (witt p)) (eta B) := by
  rw [map_add, LinearMap.add_apply, st_eta_eta, add_zero, Dfull_dotB0]

/-- Theorem thm:der-classes (B): `ad(p+kη) + νD_I ∈ Der W_{(0,B)}(a,-1)` iff `(p,ν) ∈ S_B`
(`k` arbitrary). -/
theorem der_classes_B (a ν : ℂ) (p k B : ℤ →₀ ℂ) :
    (∀ x y, (br a (-1) (witt p + eta k) + ν • DI) (dotB B x y) =
        dotB B ((br a (-1) (witt p + eta k) + ν • DI) x) y +
          dotB B x ((br a (-1) (witt p + eta k) + ν • DI) y)) ↔ Lc a 1 ν p B = 0 := by
  rw [show (∀ x y, (br a (-1) (witt p + eta k) + ν • DI) (dotB B x y) =
        dotB B ((br a (-1) (witt p + eta k) + ν • DI) x) y +
          dotB B x ((br a (-1) (witt p + eta k) + ν • DI) y)) ↔ _ from der_dotU_iff a ν _ (eta B)]
  rw [Dfull_dotB, DI_eta, Lc, one_smul, sub_eq_zero]

/-- Theorem thm:der-classes (B)(i): for `B = t^j`, `(p,ν) ∈ S_B` iff `ν = (j+a)p_0` and
`(e+j+a)p_e = 0` for `e ≠ 0`. -/
theorem der_classes_B_i (a ν : ℂ) (p k : ℤ →₀ ℂ) (j : ℤ) :
    (∀ x y, (br a (-1) (witt p + eta k) + ν • DI) (dotB (single j 1) x y) =
        dotB (single j 1) ((br a (-1) (witt p + eta k) + ν • DI) x) y +
          dotB (single j 1) x ((br a (-1) (witt p + eta k) + ν • DI) y)) ↔
      (ν = ((j:ℂ) + a) * p 0 ∧ ∀ e : ℤ, e ≠ 0 → (((j:ℂ) + a) + 1 * e) * p e = 0) := by
  rw [der_classes_B]; exact SB_A a 1 ν 1 one_ne_zero j p

@[simp] lemma epsA_add (A : ℤ) (x y : W) : epsA A (x + y) = epsA A x + epsA A y := by simp [epsA]
@[simp] lemma epsA_sub (A : ℤ) (x y : W) : epsA A (x - y) = epsA A x - epsA A y := by simp [epsA]
@[simp] lemma epsA_smul (A : ℤ) (c : ℂ) (x : W) : epsA A (c • x) = c * epsA A x := by simp [epsA]

/-! ### Example ex:circ-der: the four derivations of `(W(0,1), ∘_{L_m})` -/

lemma epsA_DI (A : ℤ) (x : W) : epsA A (DI x) = epsA A x := by
  unfold epsA
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i c => obtain ⟨_|_, n⟩ := i <;> simp [single_apply]

lemma epsA_O3 (x : W) : epsA 0 (Opow 0 2 x) = 0 := by
  unfold epsA; simp only [neg_zero]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i c =>
    obtain ⟨_|_, n⟩ := i <;> simp [Opow, single_apply]
    intro h; subst h; simp

/-- Example ex:circ-der (A): `ad L_0 - (m/2)D_I`, `ad L_m`, `ad I_{-m}`, `E - m·ad I_0`
(`E = O_3`) satisfy the derivation identity for `x ∘_{L_m} y = ε_0(x)ε_0(y)L_m` in `W(0,1)`. -/
theorem circ_der_example (m : ℤ) (x y : W) :
    let ds : List (W →ₗ[ℂ] W) := [br 0 1 (L 0) - ((m:ℂ)/2) • DI, br 0 1 (L m), br 0 1 (I (-m)),
      Opow 0 2 - (m:ℂ) • br 0 1 (I 0)]
    ∀ d ∈ ds, d (circ 0 (L m) x y) = circ 0 (L m) (d x) y + circ 0 (L m) x (d y) := by
  intro ds d hd
  have eb : ∀ z v, epsA 0 (br ((0:ℤ):ℂ) 1 z v) = 0 := epsA_br 0
  simp only [Int.cast_zero] at eb
  simp only [ds, List.mem_cons, List.mem_nil_iff, or_false] at hd
  simp only [circ_apply, map_smul]
  rcases hd with rfl | rfl | rfl | rfl
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, eb, epsA_DI]
    have : br 0 1 (L 0) (L m) = (-(m:ℂ)) • L m := by simp [L, brB]
    have hDI : DI (L m) = 0 := by simp [L]
    rw [this, hDI]
    simp only [epsA_sub, epsA_smul, eb, epsA_DI, smul_zero, sub_zero]
    module
  · simp only [eb]; have : br 0 1 (L m) (L m) = 0 := br_self 0 1 _
    simp [this]
  · simp only [eb]; have : br 0 1 (I (-m)) (L m) = 0 := by simp [I, L, brB]
    simp [this]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, eb, epsA_O3]
    have h1 : Opow 0 2 (L m) = ((m:ℂ)^2) • I m := by simp [Opow, L, I]
    have h2 : br 0 1 (I 0) (L m) = (m:ℂ) • I m := by simp [I, L, brB]
    rw [h1, h2]
    simp only [epsA_sub, epsA_smul, eb, epsA_O3, mul_zero, sub_zero, zero_mul, zero_smul, add_zero]
    module

end Wab
