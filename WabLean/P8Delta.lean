/-
  PART 8: Corollary cor:LieDelta for `δ = 0` (proved from Lemma lem:basic (B)), and the
  necessity "⇒" of Corollary cor:TPdelta for all four types of structures, given the cited
  Corollary cor:LieDelta for `δ ≠ 0` as the hypothesis `HLieDelta`.
-/
import WabLean.P8Basic
import WabLean.P7Local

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

/-- `φ` is a `δ`-derivation of the Lie algebra `W(a,b)` -/
def IsDeltaDerL (a b δ : ℂ) (φ : W →ₗ[ℂ] W) : Prop :=
  ∀ x y, φ (br a b x y) = δ • (br a b (φ x) y + br a b x (φ y))

/-- `φ` is a `δ`-derivation of `(W(a,b), [ , ], mul)` (Definition def:maps (B)) -/
def IsDeltaDerM (a b δ : ℂ) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) (φ : W →ₗ[ℂ] W) : Prop :=
  IsDeltaDerL a b δ φ ∧ ∀ x y, φ (mul x y) = δ • (mul (φ x) y + mul x (φ y))

/-- Corollary cor:LieDelta (cited, [kks26]) for `δ ≠ 0`, used as a hypothesis. -/
def HLieDelta (a b : ℂ) : Prop :=
  ∀ (δ : ℂ) (φ : W →ₗ[ℂ] W), δ ≠ 0 → IsDeltaDerL a b δ φ →
    (δ = 1 ∧ IsDer a b φ) ∨
    (δ = 1/2 ∧ ((b = -1 ∧ ∃ w, φ = st w) ∨ (b ≠ -1 ∧ ∃ c : ℂ, φ = c • LinearMap.id))) ∨
    (b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧ δ = 1/(1-b) ∧ ∃ K, φ = st (eta K)) ∨
    φ = 0

lemma epsA_I (A : ℤ) : epsA A (I (-A)) = 1 := by simp [epsA, I]

/-- Corollary cor:LieDelta, `δ = 0` (item (D) and (E)), proved here from Lemma lem:basic (B):
a `0`-derivation of `W(a,b)` is zero, unless `b = 1`, `a ∈ ℤ` and `φ = ε_a(·)u`. -/
theorem lieDelta_zero (a b : ℂ) (φ : W →ₗ[ℂ] W) (h : IsDeltaDerL a b 0 φ) :
    φ = 0 ∨ (b = 1 ∧ ∃ A : ℤ, a = A ∧ ∀ x, φ x = epsA A x • φ (I (-A))) := by
  have hker : derived a b ≤ LinearMap.ker φ := by
    rw [derived, Submodule.span_le]
    rintro z ⟨x, y, rfl⟩
    simp [LinearMap.mem_ker, h x y]
  by_cases hp : b = 1 ∧ ∃ A : ℤ, a = A
  · obtain ⟨hb, A, rfl⟩ := hp
    subst hb
    refine Or.inr ⟨rfl, A, rfl, fun x => ?_⟩
    have hm : x - epsA A x • I (-A) ∈ derived (A:ℂ) 1 := by
      rw [basic_B_kernel]; simp [epsA_I]
    have := hker hm
    rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at this
    exact this
  · left
    rw [basic_B_perfect a b hp, top_le_iff, LinearMap.ker_eq_top] at hker
    exact hker

lemma half_id (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) (c : ℂ) (x y : W) :
    (c • LinearMap.id : W →ₗ[ℂ] W) (mul x y) =
      (1/2 : ℂ) • (mul ((c • LinearMap.id : W →ₗ[ℂ] W) x) y + mul x ((c • LinearMap.id : W →ₗ[ℂ] W) y)) := by
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearMap.smul_apply, ← add_smul, smul_smul]
  congr 1; ring

lemma half_id_L (a b c : ℂ) : IsDeltaDerL a b (1/2) (c • LinearMap.id) := fun x y => half_id (br a b) c x y

lemma zero_der (a b δ : ℂ) (mul : W →ₗ[ℂ] W →ₗ[ℂ] W) : IsDeltaDerM a b δ mul 0 :=
  ⟨fun x y => by simp, fun x y => by simp⟩

lemma eps_zero_der (A : ℤ) (u : W) (φ : W →ₗ[ℂ] W) (hφ : ∀ x, φ x = epsA A x • u) :
    IsDeltaDerL (A:ℂ) 1 0 φ := fun x y => by rw [hφ, epsA_br, zero_smul, zero_smul]

/-- Corollary cor:TPdelta for `𝔄 = W_u(a,-1)` (both directions). -/
theorem TPdelta_dotU (a : ℂ) (HL : HLieDelta a (-1)) (u : W) (δ : ℂ) (φ : W →ₗ[ℂ] W) :
    IsDeltaDerM a (-1) δ (dotU u) φ ↔
      (δ = 1 ∧ IsDerM a (-1) (dotU u) φ) ∨ (δ = 1/2 ∧ ∃ w, φ = st w) ∨ φ = 0 := by
  constructor
  · intro h
    by_cases hδ : δ = 0
    · subst hδ
      rcases lieDelta_zero a (-1) φ h.1 with h0 | ⟨hb, -⟩
      · exact Or.inr (Or.inr h0)
      · norm_num at hb
    rcases HL δ φ hδ h.1 with ⟨rfl, -⟩ | ⟨rfl, (⟨-, w, hw⟩ | ⟨hb, -⟩)⟩ | ⟨-, -, hb, -⟩ | h0
    · exact Or.inl ⟨rfl, fun x y => by simpa using h.1 x y, fun x y => by simpa using h.2 x y⟩
    · exact Or.inr (Or.inl ⟨rfl, w, hw⟩)
    · exact absurd rfl hb
    · exact absurd rfl hb
    · exact Or.inr (Or.inr h0)
  · rintro (⟨rfl, hd⟩ | ⟨rfl, w, rfl⟩ | rfl)
    · exact ⟨fun x y => by simpa using hd.1 x y, fun x y => by simpa using hd.2 x y⟩
    · exact ⟨fun x y => (TPdelta_B a u w x y).1, fun x y => (TPdelta_B a u w x y).2⟩
    · exact zero_der _ _ _ _

/-- Corollary cor:TPdelta for `𝔄 = (W(a,b), ·_B)`, `b ≠ ±1` (both directions). -/
theorem TPdelta_dotB (a b : ℂ) (hb1 : b ≠ 1) (hbm : b ≠ -1) (HL : HLieDelta a b) (B : ℤ →₀ ℂ)
    (δ : ℂ) (φ : W →ₗ[ℂ] W) :
    IsDeltaDerM a b δ (dotB B) φ ↔
      (δ = 1 ∧ IsDerM a b (dotB B) φ) ∨ (δ = 1/2 ∧ ∃ c : ℂ, φ = c • LinearMap.id) ∨
      (b ≠ 0 ∧ δ = 1/(1-b) ∧ ∃ K, φ = st (eta K)) ∨ φ = 0 := by
  constructor
  · intro h
    by_cases hδ : δ = 0
    · subst hδ
      rcases lieDelta_zero a b φ h.1 with h0 | ⟨hb, -⟩
      · exact Or.inr (Or.inr (Or.inr h0))
      · exact absurd hb hb1
    rcases HL δ φ hδ h.1 with ⟨rfl, -⟩ | ⟨rfl, (⟨hb, -⟩ | ⟨-, c, hc⟩)⟩ | ⟨hb0, -, -, hδ', K, hK⟩ | h0
    · exact Or.inl ⟨rfl, fun x y => by simpa using h.1 x y, fun x y => by simpa using h.2 x y⟩
    · exact absurd hb hbm
    · exact Or.inr (Or.inl ⟨rfl, c, hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hb0, hδ', K, hK⟩))
    · exact Or.inr (Or.inr (Or.inr h0))
  · rintro (⟨rfl, hd⟩ | ⟨rfl, c, rfl⟩ | ⟨-, rfl, K, rfl⟩ | rfl)
    · exact ⟨fun x y => by simpa using hd.1 x y, fun x y => by simpa using hd.2 x y⟩
    · exact ⟨half_id_L a b c, fun x y => half_id _ c x y⟩
    · exact ⟨fun x y => (TPdelta_C a b hb1 K B x y).1, fun x y => (TPdelta_C a b hb1 K B x y).2⟩
    · exact zero_der _ _ _ _

/-- Corollary cor:TPdelta for `𝔄 = (W(a,1), ⋆_B)` (both directions). -/
theorem TPdelta_starB (a : ℂ) (HL : HLieDelta a 1) (B : ℤ →₀ ℂ) (δ : ℂ) (φ : W →ₗ[ℂ] W) :
    IsDeltaDerM a 1 δ (starB a B) φ ↔
      (δ = 1 ∧ IsDerM a 1 (starB a B) φ) ∨ (δ = 1/2 ∧ ∃ c : ℂ, φ = c • LinearMap.id) ∨
      (δ = 0 ∧ ∃ A : ℤ, a = A ∧ ∃ u : W, ∀ x, φ x = epsA A x • u) ∨ φ = 0 := by
  constructor
  · intro h
    by_cases hδ : δ = 0
    · subst hδ
      rcases lieDelta_zero a 1 φ h.1 with h0 | ⟨-, A, hA, hφ⟩
      · exact Or.inr (Or.inr (Or.inr h0))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, A, hA, _, hφ⟩))
    rcases HL δ φ hδ h.1 with ⟨rfl, -⟩ | ⟨rfl, (⟨hb, -⟩ | ⟨-, c, hc⟩)⟩ | ⟨-, hb, -⟩ | h0
    · exact Or.inl ⟨rfl, fun x y => by simpa using h.1 x y, fun x y => by simpa using h.2 x y⟩
    · norm_num at hb
    · exact Or.inr (Or.inl ⟨rfl, c, hc⟩)
    · exact absurd rfl hb
    · exact Or.inr (Or.inr (Or.inr h0))
  · rintro (⟨rfl, hd⟩ | ⟨rfl, c, rfl⟩ | ⟨rfl, A, rfl, u, hφ⟩ | rfl)
    · exact ⟨fun x y => by simpa using hd.1 x y, fun x y => by simpa using hd.2 x y⟩
    · exact ⟨half_id_L a 1 c, fun x y => half_id _ c x y⟩
    · refine ⟨eps_zero_der A u φ hφ, fun x y => ?_⟩
      rw [hφ, (TPdelta_D A B u x y).2, zero_smul]
    · exact zero_der _ _ _ _

/-- Corollary cor:TPdelta for `𝔄 = (W(A,1), ∘_w)` (both directions). -/
theorem TPdelta_circ (A : ℤ) (HL : HLieDelta (A:ℂ) 1) (w : W) (δ : ℂ) (φ : W →ₗ[ℂ] W) :
    IsDeltaDerM (A:ℂ) 1 δ (circ A w) φ ↔
      (δ = 1 ∧ IsDerM (A:ℂ) 1 (circ A w) φ) ∨ (δ = 1/2 ∧ ∃ c : ℂ, φ = c • LinearMap.id) ∨
      (δ = 0 ∧ epsA A w = 0 ∧ ∃ u : W, ∀ x, φ x = epsA A x • u) ∨ φ = 0 := by
  constructor
  · intro h
    by_cases hδ : δ = 0
    · subst hδ
      rcases lieDelta_zero (A:ℂ) 1 φ h.1 with h0 | ⟨-, A', hA', hφ⟩
      · exact Or.inr (Or.inr (Or.inr h0))
      have hAA : A' = A := Int.cast_injective (α := ℂ) hA'.symm
      subst hAA
      set u := φ (I (-A'))
      have hw := h.2 (I (-A')) (I (-A'))
      rw [zero_smul, circ_apply, epsA_I, mul_one, one_smul, hφ] at hw
      rcases smul_eq_zero.1 hw with hw0 | hu0
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hw0, u, hφ⟩))
      · refine Or.inr (Or.inr (Or.inr (LinearMap.ext fun x => ?_)))
        rw [hφ, hu0, smul_zero, LinearMap.zero_apply]
    rcases HL δ φ hδ h.1 with ⟨rfl, -⟩ | ⟨rfl, (⟨hb, -⟩ | ⟨-, c, hc⟩)⟩ | ⟨-, hb, -⟩ | h0
    · exact Or.inl ⟨rfl, fun x y => by simpa using h.1 x y, fun x y => by simpa using h.2 x y⟩
    · norm_num at hb
    · exact Or.inr (Or.inl ⟨rfl, c, hc⟩)
    · exact absurd rfl hb
    · exact Or.inr (Or.inr (Or.inr h0))
  · rintro (⟨rfl, hd⟩ | ⟨rfl, c, rfl⟩ | ⟨rfl, hw, u, hφ⟩ | rfl)
    · exact ⟨fun x y => by simpa using hd.1 x y, fun x y => by simpa using hd.2 x y⟩
    · exact ⟨half_id_L _ 1 c, fun x y => half_id _ c x y⟩
    · refine ⟨eps_zero_der A u φ hφ, fun x y => ?_⟩
      rw [hφ, (TPdelta_E A w hw u x y).2, zero_smul]
    · exact zero_der _ _ _ _

end Wab
