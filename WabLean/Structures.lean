/-
  Part 2 (Structures): transposed δ-Poisson structures on W(a,b) (sufficiency part of
  Theorem thm:TdPstructures = [kks26, Cor. 24]), the quasi-derivations listed in
  Theorem thm:LieQDer / table (E1)-(E7) (sufficiency part of [kks26, Thm 23]),
  the derivations D_I, O_1..O_4 (Theorem thm:LieDer, "⊇"), the twists (T1)-(T3)
  (Lemma lem:qaut-suff (A)), the unipotent automorphisms id + N,
  Lemma lem:sigma, Lemma lem:transport, Example ex:inner, Corollary cor:LieQAut-m (sufficiency).
-/
import WabLean.Core

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-! ### Laurent polynomials in the ideal, `D_a` on the ideal -/

/-- `Q ↦ Qη`: a Laurent polynomial (finitely supported `ℤ → ℂ`) placed in the ideal `I`. -/
noncomputable def eta : (ℤ →₀ ℂ) →ₗ[ℂ] W := Finsupp.lmapDomain ℂ ℂ (fun j => (true, j))

@[simp] lemma eta_single (j : ℤ) (c : ℂ) : eta (single j c) = single (true, j) c := by
  simp [eta]

/-- `𝒟(L_n) = 0`, `𝒟(I_m) = (m+a) I_m`, i.e. `𝒟(P + Qη) = D_a(Q)η`. -/
noncomputable def DaB (a : ℂ) : Idx → W
  | (false, _) => 0
  | (true, m) => single (true, m) ((m:ℂ) + a)

noncomputable def Da (a : ℂ) : W →ₗ[ℂ] W := linearCombination ℂ (DaB a)

@[simp] lemma Da_single (a : ℂ) (i : Idx) (c : ℂ) : Da a (single i c) = c • DaB a i := by
  simp [Da, linearCombination_single]

/-! ### Transposed δ-Poisson structures (Definition def:tdp) -/

/-- `mul` is a transposed δ-Poisson structure on the Lie algebra `W(a,b)`. -/
def IsTdP (a b δ : ℂ) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) : Prop :=
  (∀ x y, mul x y = mul y x) ∧ (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
  (∀ x y z, mul x (br a b y z) = δ • (br a b (mul x y) z + br a b y (mul x z)))

/-- `x ·_u y = uxy` (standard product). -/
noncomputable def dotU (u : W) : W →ₗ[ℂ] W →ₗ[ℂ] W := st.compr₂ (st u)
/-- `x ·_B y = (Bη)xy = BPP'η`. -/
noncomputable def dotB (B : ℤ →₀ ℂ) : W →ₗ[ℂ] W →ₗ[ℂ] W := dotU (eta B)
/-- `x ⋆_B y = D_a(BPP')η`. -/
noncomputable def starB (a : ℂ) (B : ℤ →₀ ℂ) : W →ₗ[ℂ] W →ₗ[ℂ] W :=
  st.compr₂ (Da a ∘ₗ st (eta B))
/-- `ε_a(x)` = coefficient of `I_{-a}` (for `a = A ∈ ℤ`). -/
def epsA (A : ℤ) (x : W) : ℂ := x (true, -A)
/-- `x ∘_w y = ε_a(x) ε_a(y) w`. -/
noncomputable def circ (A : ℤ) (w : W) : W →ₗ[ℂ] W →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun x y => (epsA A x * epsA A y) • w)
    (by intros; simp [epsA, add_mul, add_smul])
    (by intros; simp [epsA, smul_smul, mul_assoc])
    (by intros; simp [epsA, mul_add, add_smul])
    (by intros; simp [epsA, smul_smul]; ring_nf)

@[simp] lemma dotU_apply (u x y : W) : dotU u x y = st u (st x y) := rfl
@[simp] lemma dotB_apply (B : ℤ →₀ ℂ) (x y : W) : dotB B x y = st (eta B) (st x y) := rfl
@[simp] lemma starB_apply (a : ℂ) (B : ℤ →₀ ℂ) (x y : W) :
    starB a B x y = Da a (st (eta B) (st x y)) := rfl
@[simp] lemma circ_apply (A : ℤ) (w x y : W) : circ A w x y = (epsA A x * epsA A y) • w := rfl

lemma st_left_comm (x y z : W) : st x (st y z) = st y (st x z) := by
  rw [← st_assoc, st_comm x y, st_assoc]

theorem dotU_comm (u x y : W) : dotU u x y = dotU u y x := by simp [st_comm x y]

theorem dotU_assoc (u x y z : W) : dotU u (dotU u x y) z = dotU u x (dotU u y z) := by
  simp only [dotU_apply, st_assoc]
  rw [st_left_comm x u]

/-- (A) with `b = -1`: `·_u` is a transposed Poisson (δ = ½) structure on `W(a,-1)`, every `u`. -/
theorem tdp_dotU (a : ℂ) (u : W) : IsTdP a (-1) (1/2) (dotU u) := by
  refine ⟨dotU_comm u, dotU_assoc u, fun x y z => ?_⟩
  have h := lem_Rw_1 a (st u x) y z
  simp only [dotU_apply, ← st_assoc] at h ⊢
  rw [← h, smul_smul]; norm_num

/-- The key identity for `u ∈ I` and arbitrary `b`: `(1-b) u x[y,z] = [uxy,z] + [y,uxz]`. -/
theorem dotB_identity (a b : ℂ) (B : ℤ →₀ ℂ) (x y z : W) :
    (1 - b) • st (eta B) (st x (br a b y z)) =
      br a b (st (eta B) (st x y)) z + br a b y (st (eta B) (st x z)) := by
  wab_ind B i c => wab_ind x j d => wab_ind y k e => wab_ind z l f =>
    obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, n⟩ := k <;> obtain ⟨_|_, p⟩ := l <;>
      simp [brB, stB] <;> coef_tac

/-- (A) with `b ≠ ±1` (and also `b = -1`): `·_B` is a transposed `1/(1-b)`-Poisson structure. -/
theorem tdp_dotB (a b : ℂ) (hb : b ≠ 1) (B : ℤ →₀ ℂ) : IsTdP a b (1/(1-b)) (dotB B) := by
  refine ⟨dotU_comm _, dotU_assoc _, fun x y z => ?_⟩
  have h := dotB_identity a b B x y z
  have hb' : (1 - b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  simp only [dotB_apply]
  rw [← h, smul_smul, one_div, inv_mul_cancel₀ hb', one_smul]

lemma st_eta_Da (a : ℂ) (B : ℤ →₀ ℂ) (v : W) : st (eta B) (Da a v) = 0 := by
  wab_ind B i c => wab_ind v j d =>
    obtain ⟨_|_, m⟩ := j <;> simp [DaB, stB]

/-- The key identity for `⋆_B` (`b = 1`): `D_a(u x[y,z]) = [D_a(uxy),z] + [y,D_a(uxz)]`. -/
theorem starB_identity (a : ℂ) (B : ℤ →₀ ℂ) (x y z : W) :
    Da a (st (eta B) (st x (br a 1 y z))) =
      br a 1 (Da a (st (eta B) (st x y))) z + br a 1 y (Da a (st (eta B) (st x z))) := by
  wab_ind B i c => wab_ind x j d => wab_ind y k e => wab_ind z l f =>
    obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, n⟩ := k <;> obtain ⟨_|_, p⟩ := l <;>
      simp [brB, stB, DaB] <;> coef_tac

/-- (B) `⋆_B` is a transposed 1-Poisson structure on `W(a,1)`. -/
theorem tdp_starB (a : ℂ) (B : ℤ →₀ ℂ) : IsTdP a 1 1 (starB a B) := by
  refine ⟨fun x y => by simp [st_comm x y], fun x y z => ?_, fun x y z => ?_⟩
  · simp only [starB_apply]
    rw [st_comm (Da a _) z, ← st_assoc (eta B) z, st_comm (eta B) z, st_assoc z,
      st_eta_Da, map_zero, map_zero]
    rw [← st_assoc (eta B) x, st_comm (eta B) x, st_assoc x, st_eta_Da, map_zero, map_zero]
  · rw [one_smul]; exact starB_identity a B x y z

lemma epsA_brB (A : ℤ) (i j : Idx) : (brB (A:ℂ) 1 i j) (true, -A) = 0 := by
  obtain ⟨_|_, n⟩ := i <;> obtain ⟨_|_, m⟩ := j <;> simp only [brB]
  · simp [single_apply]
  · rw [Finsupp.single_apply]; split_ifs with h
    · simp only [Prod.mk.injEq, true_and] at h
      have : (m:ℂ) = -A - n := by exact_mod_cast (by omega : m = -A - n)
      rw [this]; ring
    · rfl
  · rw [Finsupp.single_apply]; split_ifs with h
    · simp only [Prod.mk.injEq, true_and] at h
      have : (m:ℂ) = -A - n := by exact_mod_cast (by omega : m = -A - n)
      rw [this]; ring
    · rfl
  · simp

lemma epsA_br (A : ℤ) (y z : W) : epsA A (br (A:ℂ) 1 y z) = 0 := by
  unfold epsA
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i c =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single j d => simp [epsA_brB]

/-- (C) `∘_w` is a transposed 0-Poisson structure on `W(a,1)`, `a = A ∈ ℤ`. -/
theorem tdp_circ (A : ℤ) (w : W) : IsTdP (A:ℂ) 1 0 (circ A w) := by
  refine ⟨fun x y => by simp [mul_comm], fun x y z => ?_, fun x y z => ?_⟩
  · simp [epsA, smul_smul]; ring_nf
  · simp [epsA_br]

/-! ### Quasi-derivations (Definition def:maps (A)) and the sufficiency part of [kks26, Thm 23] -/

/-- `(D,F)` is a quasi-derivation of the Lie algebra `W(a,b)`. -/
def IsQDer (a b : ℂ) (D F : W →ₗ[ℂ] W) : Prop :=
  ∀ x y, D (br a b x y) = br a b (F x) y + br a b x (F y)

/-- Build a linear map from images of basis vectors. -/
noncomputable def ofB (f : Idx → W) : W →ₗ[ℂ] W := linearCombination ℂ f

@[simp] lemma ofB_single (f : Idx → W) (i : Idx) (c : ℂ) : ofB f (single i c) = c • f i := by
  simp [ofB, linearCombination_single]

/-- A pair given on the basis is a quasi-derivation iff the identity holds on basis pairs. -/
theorem isQDer_of_basis (a b : ℂ) (D F : W →ₗ[ℂ] W)
    (h : ∀ i j : Idx, D (brB a b i j) = br a b (F (single i 1)) (single j 1) +
      br a b (single i 1) (F (single j 1))) : IsQDer a b D F := by
  intro x y
  wab_ind x i c => wab_ind y j d =>
    have hij := h i j
    have e1 : single i c = c • single i (1:ℂ) := by simp
    have e2 : single j d = d • single j (1:ℂ) := by simp
    rw [e1, e2]; simp only [map_smul, LinearMap.smul_apply, br_single, one_mul, one_smul] at hij ⊢
    rw [hij, smul_add]; simp [smul_smul, mul_comm]

/-- `R'_{t^i}`: `L_n ↦ L_{n+i}`, `I_n ↦ -b I_{n+i}`; `T_{t^i}`: `L_n ↦ 2L_{n+i}`, `I_n ↦ (1-b)I_{n+i}`. -/
noncomputable def Rp (b : ℂ) (i : ℤ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, n+i) 1 | (true, n) => single (true, n+i) (-b)
noncomputable def Tv (b : ℂ) (i : ℤ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (false, n+i) 2 | (true, n) => single (true, n+i) (1-b)
/-- `R_{t^iη}`: `L_n ↦ I_{n+i}`, `I_n ↦ 0`. -/
noncomputable def RK (i : ℤ) : W →ₗ[ℂ] W := ofB fun
  | (false, n) => single (true, n+i) 1 | (true, _) => 0

theorem qder_T_R (a b : ℂ) (i : ℤ) : IsQDer a b (Tv b i) (Rp b i) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [Tv, Rp, brB] <;> coef_tac

theorem qder_RK (a b : ℂ) (i : ℤ) : IsQDer a b ((1 - b) • RK i) (RK i) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [RK, brB] <;> coef_tac

/-- (E1), `b = 0`: `p₀(t^i)`. -/
theorem qder_E1 (a : ℂ) (i : ℤ) :
    IsQDer a 0 (ofB fun | (false, n) => single (true, n+i) ((n:ℂ)+i+a) | (true, _) => 0)
               (ofB fun | (false, n) => single (true, n+i) (n:ℂ) | (true, _) => 0) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [brB] <;> coef_tac

/-- (E2), `b = 0`, `a ∉ ℤ`: `𝔞(t^i)`. -/
theorem qder_E2a (a : ℂ) (ha : ∀ m : ℤ, (m:ℂ) + a ≠ 0) (i : ℤ) :
    IsQDer a 0 0 (ofB fun | (false, n) => single (true, n+i) (1/((n:ℂ)+i+a)) | (true, _) => 0) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [brB]
  all_goals
    first
    | (have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); have h2 : (m:ℂ) + i + a ≠ 0 := fun hh => ha (m+i) (by push_cast; exact hh); have h3 : (n:ℂ) + m + a ≠ 0 := fun hh => ha (n+m) (by push_cast; exact hh); have h4 : (n:ℂ) + a ≠ 0 := ha n; have h5 : (m:ℂ) + a ≠ 0 := ha m; field_simp <;> ring1)
    | (ext ⟨t, p⟩; rcases t with _ | _ <;> simp [single_apply] <;> split_ifs <;>
        first | omega | rfl | (subst_vars; (try push_cast); have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); have h2 : (m:ℂ) + i + a ≠ 0 := fun hh => ha (m+i) (by push_cast; exact hh); have h3 : (n:ℂ) + m + a ≠ 0 := fun hh => ha (n+m) (by push_cast; exact hh); have h4 : (n:ℂ) + a ≠ 0 := ha n; have h5 : (m:ℂ) + a ≠ 0 := ha m; field_simp <;> ring1) | (have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); field_simp <;> ring1) | (simp_all; done))

/-- (E2), `b = 0`, `a ∉ ℤ`: `𝔮₀(t^i)`. -/
theorem qder_E2q (a : ℂ) (ha : ∀ m : ℤ, (m:ℂ) + a ≠ 0) (i : ℤ) :
    IsQDer a 0 (ofB fun | (false, _) => 0 | (true, n) => single (true, n+i) 1)
               (ofB fun | (false, _) => 0 | (true, n) => single (true, n+i) (((n:ℂ)+a)/((n:ℂ)+i+a))) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [brB]
  all_goals
    first
    | (have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); have h2 : (m:ℂ) + i + a ≠ 0 := fun hh => ha (m+i) (by push_cast; exact hh); have h3 : (n:ℂ) + m + a ≠ 0 := fun hh => ha (n+m) (by push_cast; exact hh); have h4 : (n:ℂ) + a ≠ 0 := ha n; have h5 : (m:ℂ) + a ≠ 0 := ha m; field_simp <;> ring1)
    | (ext ⟨t, p⟩; rcases t with _ | _ <;> simp [single_apply] <;> split_ifs <;>
        first | omega | rfl | (subst_vars; (try push_cast); have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); have h2 : (m:ℂ) + i + a ≠ 0 := fun hh => ha (m+i) (by push_cast; exact hh); have h3 : (n:ℂ) + m + a ≠ 0 := fun hh => ha (n+m) (by push_cast; exact hh); have h4 : (n:ℂ) + a ≠ 0 := ha n; have h5 : (m:ℂ) + a ≠ 0 := ha m; field_simp <;> ring1) | (have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); field_simp <;> ring1) | (simp_all; done))

/-- (E4), `b = 1`: `p₁(t^i)`. -/
theorem qder_E4 (a : ℂ) (i : ℤ) :
    IsQDer a 1 (ofB fun | (false, n) => single (true, n+i) ((n:ℂ)*((n:ℂ)+i+a)) | (true, _) => 0)
               (ofB fun | (false, n) => single (true, n+i) ((n:ℂ)^2) | (true, _) => 0) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [brB] <;> coef_tac

/-- (E5), `b = 1`, `a ∉ ℤ`: `𝔮₁(t^i)`. -/
theorem qder_E5 (a : ℂ) (ha : ∀ m : ℤ, (m:ℂ) + a ≠ 0) (i : ℤ) :
    IsQDer a 1 (ofB fun | (false, _) => 0 | (true, n) => single (true, n+i) (((n:ℂ)+i+a)/((n:ℂ)+a)))
               (ofB fun | (false, _) => 0 | (true, n) => single (true, n+i) 1) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [brB]
  all_goals
    first
    | (have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); have h2 : (m:ℂ) + i + a ≠ 0 := fun hh => ha (m+i) (by push_cast; exact hh); have h3 : (n:ℂ) + m + a ≠ 0 := fun hh => ha (n+m) (by push_cast; exact hh); have h4 : (n:ℂ) + a ≠ 0 := ha n; have h5 : (m:ℂ) + a ≠ 0 := ha m; field_simp <;> ring1)
    | (ext ⟨t, p⟩; rcases t with _ | _ <;> simp [single_apply] <;> split_ifs <;>
        first | omega | rfl | (subst_vars; (try push_cast); have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); have h2 : (m:ℂ) + i + a ≠ 0 := fun hh => ha (m+i) (by push_cast; exact hh); have h3 : (n:ℂ) + m + a ≠ 0 := fun hh => ha (n+m) (by push_cast; exact hh); have h4 : (n:ℂ) + a ≠ 0 := ha n; have h5 : (m:ℂ) + a ≠ 0 := ha m; field_simp <;> ring1) | (have h1 : (n:ℂ) + i + a ≠ 0 := fun hh => ha (n+i) (by push_cast; exact hh); field_simp <;> ring1) | (simp_all; done))

/-- (E7), `b = 2`: `p₂(t^i)`. -/
theorem qder_E7 (a : ℂ) (i : ℤ) :
    IsQDer a 2
      (ofB fun | (false, n) => single (true, n+i) (((n:ℂ)-1)*((n:ℂ)+i+a)*((n:ℂ)+i+a+1)) | (true, _) => 0)
      (ofB fun | (false, n) => single (true, n+i) ((n:ℂ)*((n:ℂ)-1)*((n:ℂ)+i+a+1)) | (true, _) => 0) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [brB] <;> coef_tac

/-- (E3), `b = 0`, `a = A ∈ ℤ`: `I_{-a}` is central, hence `(0,Φ)` is a quasi-derivation for
every linear `Φ : W → ℂ I_{-a}`. -/
theorem central_I (A : ℤ) (y : W) : br (A:ℂ) 0 (I (-A)) y = 0 := by
  wab_ind y j d => obtain ⟨_|_, m⟩ := j <;> simp [I, brB]

theorem qder_E3 (A : ℤ) (φ : W →ₗ[ℂ] ℂ) :
    IsQDer (A:ℂ) 0 0 (φ.smulRight (I (-A))) := by
  intro x y
  simp only [LinearMap.zero_apply, LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply]
  rw [central_I, br_antisymm (A:ℂ) 0 x, central_I]; simp

/-- (E6), `b = 1`, `a = A ∈ ℤ`: `(Φ',0)` with `Φ'(x) = ε_a(x) u`. -/
theorem qder_E6 (A : ℤ) (u : W) :
    IsQDer (A:ℂ) 1 ((Finsupp.lapply (true, -A)).smulRight u) 0 := by
  intro x y
  have := epsA_br A x y
  simp only [epsA] at this
  simp [this]

/-! ### Derivations `D_I`, `O_1, …, O_4` (Theorem thm:LieDer, "⊇") -/

def IsDer (a b : ℂ) (d : W →ₗ[ℂ] W) : Prop := IsQDer a b d d

noncomputable def DI : W →ₗ[ℂ] W := ofB fun | (false, _) => 0 | (true, n) => single (true, n) 1

theorem der_DI (a b : ℂ) : IsDer a b DI := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [DI, brB] <;> coef_tac

/-- `O_j(L_n) = n^e I_{n-a}` (`a = A`). -/
noncomputable def Opow (A : ℤ) (e : ℕ) : W →ₗ[ℂ] W :=
  ofB fun | (false, n) => single (true, n - A) ((n:ℂ)^e) | (true, _) => 0

theorem der_O1 (A : ℤ) : IsDer (A:ℂ) 0 (Opow A 0) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [Opow, brB] <;> coef_tac
theorem der_O2 (A : ℤ) : IsDer (A:ℂ) 0 (Opow A 1) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [Opow, brB] <;> coef_tac
theorem der_O3 (A : ℤ) : IsDer (A:ℂ) 1 (Opow A 2) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [Opow, brB] <;> coef_tac
theorem der_O4 (A : ℤ) : IsDer (A:ℂ) 2 (Opow A 3) := by
  apply isQDer_of_basis; rintro ⟨_|_, n⟩ ⟨_|_, m⟩ <;> simp [Opow, brB] <;> coef_tac

/-- negative control: `O_3` (the `b = 1` map) is NOT a derivation of `W(0,0)`. -/
theorem not_der_O3_b0 : ¬ IsDer 0 0 (Opow 0 2) := by
  intro h
  have := congrArg (fun z : W => z (true, 3)) (h (single (false,2) 1) (single (false,1) 1))
  simp [Opow, brB, single_apply] at this
  norm_num at this

theorem der_ad (a b : ℂ) (z : W) : IsDer a b (br a b z) := by
  intro x y
  have h := jacobi a b z x y
  have h1 : br a b x (br a b y z) = - br a b x (br a b z y) := by
    rw [br_antisymm a b y z, map_neg]
  have h2 : br a b y (br a b z x) = - br a b (br a b z x) y := br_antisymm a b _ _
  rw [h1, h2] at h
  linear_combination (norm := module) h

/-! ### Automorphisms `id + N` (Lemma lem:qaut-suff (B), Corollary cor:LieAut "⇐") -/

def IsAut (a b : ℂ) (f : W →ₗ[ℂ] W) : Prop := ∀ x y, f (br a b x y) = br a b (f x) (f y)

lemma br_I_I (a b : ℂ) (k k' : ℤ →₀ ℂ) (x y : W) :
    br a b (br a b (eta k) x) (br a b (eta k') y) = 0 := by
  wab_ind k i c => wab_ind k' i2 c2 => wab_ind x j d => wab_ind y l e =>
    obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, n⟩ := l <;> simp [brB]

/-- `exp(ad kη) = id + ad(kη)` is an automorphism of `W(a,b)` for all `a,b` and `k ∈ ℂ[t^{±1}]`. -/
theorem aut_exp_ad (a b : ℂ) (k : ℤ →₀ ℂ) :
    IsAut a b (LinearMap.id + br a b (eta k)) := by
  intro x y
  have hd := der_ad a b (eta k) x y
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, LinearMap.add_apply, br_I_I]
  rw [hd]; abel

/-- generic: `id + N` is an automorphism for a derivation `N` with `[N x, N y] = 0`. -/
theorem aut_id_add (a b : ℂ) (N : W →ₗ[ℂ] W) (hN : IsDer a b N)
    (h0 : ∀ x y, br a b (N x) (N y) = 0) : IsAut a b (LinearMap.id + N) := by
  intro x y
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, LinearMap.add_apply, h0, hN x y]
  abel

theorem aut_id_add_O (A : ℤ) (b : ℂ) (e : ℕ) (hO : IsDer (A:ℂ) b (Opow A e)) :
    IsAut (A:ℂ) b (LinearMap.id + Opow A e) := by
  apply aut_id_add _ _ _ hO
  intro x y
  wab_ind x i c => wab_ind y j d =>
    obtain ⟨_|_, m⟩ := i <;> obtain ⟨_|_, n⟩ := j <;> simp [Opow, brB]

/-! ### Lemma lem:sigma and Lemma lem:transport -/

/-- Lemma lem:sigma / lem:transport, the `σ`-part: `σ(x·_u y) = σ(x) ·_{σ(u)} σ(y)`;
for `u = Bη` this is `B' = μ t^s B(γt^ε)`. -/
theorem sigma_dotU (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (u x y : W) :
    sig ε s γ μ (dotU u x y) = dotU (sig ε s γ μ u) (sig ε s γ μ x) (sig ε s γ μ y) :=
  sigma_st3 ε s γ μ hε hγ u x y

/-- `σ ∘ 𝒟 = ε 𝒟 ∘ σ` (uses `s + a = εa`). -/
theorem sigma_Da (a : ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hs : (s:ℂ) + a = ε * a) (v : W) : sig ε s γ μ (Da a v) = (ε:ℂ) • Da a (sig ε s γ μ v) := by
  rcases hε with rfl | rfl
  · have hs0 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by push_cast at hs; linear_combination hs)
    subst hs0
    wab_ind v i c => obtain ⟨_|_, n⟩ := i <;> simp [DaB, sigB] <;> coef_tac
  · have ha : a = -(s:ℂ)/2 := by push_cast at hs; linear_combination hs/2
    subst ha
    wab_ind v i c => obtain ⟨_|_, n⟩ := i <;> simp [DaB, sigB] <;> coef_tac

/-- Lemma lem:sigma (B): `σ(x ⋆_B y) = σ(x) ⋆_{εB'} σ(y)`, `B'η = σ(Bη)`. -/
theorem sigma_starB (a : ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hs : (s:ℂ) + a = ε * a) (u x y : W) :
    sig ε s γ μ (Da a (st u (st x y))) =
      (ε:ℂ) • Da a (st (sig ε s γ μ u) (st (sig ε s γ μ x) (sig ε s γ μ y))) := by
  rw [sigma_Da a ε s γ μ hε hs, sigma_st3 ε s γ μ hε hγ]

/-- `id + N` preserves `·_B` when `N` takes values in `I` and kills `I`:
products with an `I`-factor vanish. -/
lemma dotB_eta (B k : ℤ →₀ ℂ) (x : W) : st (eta B) (st x (eta k)) = 0 := by
  wab_ind B i c => wab_ind k j d => wab_ind x l e =>
    obtain ⟨_|_, m⟩ := l <;> simp [stB]

/-- `exp(ad kη) = id + ad(kη)` on `W(a,-1)`. -/
noncomputable def Ek (a : ℂ) (k : ℤ →₀ ℂ) : W →ₗ[ℂ] W := LinearMap.id + br a (-1) (eta k)

/-- The linear part of Lemma lem:transport: `[kη,uxy] = u[kη,x]y + ux[kη,y] - D_a(kA)η·xy`. -/
theorem transport_linear (a : ℂ) (k : ℤ →₀ ℂ) (u x y : W) :
    br a (-1) (eta k) (st u (st x y)) =
      st u (st (br a (-1) (eta k) x) y) + st u (st x (br a (-1) (eta k) y)) -
        st (Da a (st (eta k) u)) (st x y) := by
  wab_ind k i c => wab_ind u j d => wab_ind x l e => wab_ind y m f =>
    obtain ⟨_|_, p⟩ := j <;> obtain ⟨_|_, q⟩ := l <;> obtain ⟨_|_, r⟩ := m <;>
      simp [brB, stB, DaB] <;> coef_tac

lemma st_adk_adk (a b : ℂ) (k k' : ℤ →₀ ℂ) (x y : W) :
    st (br a b (eta k) x) (br a b (eta k') y) = 0 := by
  wab_ind k i c => wab_ind k' i2 c2 => wab_ind x j d => wab_ind y l e =>
    obtain ⟨_|_, m⟩ := j <;> obtain ⟨_|_, n⟩ := l <;> simp [brB, stB]

lemma st_Da_adk (a b : ℂ) (k : ℤ →₀ ℂ) (v x : W) : st (Da a v) (br a b (eta k) x) = 0 := by
  wab_ind v i c => wab_ind k j d => wab_ind x l e =>
    obtain ⟨_|_, m⟩ := i <;> obtain ⟨_|_, n⟩ := l <;> simp [brB, stB, DaB]

/-- Lemma lem:transport, the `exp(ad kη)`-part (`b = -1`):
`E(x ·_u y) = E(x) ·_{u'} E(y)` with `E = id + ad(kη)` and `u' = u - D_a(kA)η`,
where `D_a(kA)η = 𝒟((kη)·u)`. -/
theorem transport (a : ℂ) (k : ℤ →₀ ℂ) (u x y : W) :
    Ek a k (dotU u x y) =
      dotU (u - Da a (st (eta k) u)) (Ek a k x)
        (Ek a k y) := by
  simp only [Ek, dotU_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, st_adk_adk, map_zero, add_zero]
  rw [transport_linear]
  have e1 : st (Da a (st (eta k) u)) (st x (br a (-1) (eta k) y)) = 0 := by
    rw [st_left_comm, st_Da_adk, map_zero]
  have e2 : st (Da a (st (eta k) u)) (st (br a (-1) (eta k) x) y) = 0 := by
    rw [← st_assoc]; simp [st_Da_adk]
  rw [e1, e2]; abel

/-- Example ex:inner: `exp(ad I_1)` is an isomorphism `W_{(1,0)} → W_{(1,-(1+a)t)}`. -/
theorem example_inner (a : ℂ) (x y : W) :
    Ek a (single 1 1) (dotU (L 0) x y) =
      dotU (L 0 - ((1:ℂ) + a) • I 1) (Ek a (single 1 1) x)
        (Ek a (single 1 1) y) := by
  have h := transport a (single 1 1) (L 0) x y
  have e2 : Da a (st (eta (single 1 1)) (L 0)) = ((1:ℂ) + a) • I 1 := by
    simp [I, L, stB, DaB]
  rw [e2] at h; exact h

/-- the product of Example ex:inner on basis elements: `L_n·L_m = L_{n+m} - (1+a) I_{n+m+1}`. -/
example (a : ℂ) (n m : ℤ) :
    dotU (L 0 - ((1:ℂ) + a) • I 1) (L n) (L m) = L (n+m) - ((1:ℂ) + a) • I (n+m+1) := by
  simp [L, I, stB, map_sub]; coef_tac

/-- Corollary cor:LieQAut-m, sufficiency: `(R_{w²} f, R_w f)` is a quasi-automorphism of
`W(a,-1)` for every automorphism `f` and every `w`. -/
theorem qaut_Rw (a : ℂ) (f : W →ₗ[ℂ] W) (hf : IsAut a (-1) f) (w x y : W) :
    st (st w w) (f (br a (-1) x y)) = br a (-1) (st w (f x)) (st w (f y)) := by
  rw [hf, lem_Rw_2]

end Wab
