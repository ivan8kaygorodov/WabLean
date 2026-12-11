/-
  PART 9, §3: Example ex:typeIII — three particular cases of Theorem thm:typeIII.
  (1) `A = 1 + t`: exactly two classes; (2) `A = 1 + t²`, `a ∉ ℤ`: `[β₀:β₁] ~ [β₀:-β₁]`;
  (3) `A = t^{-1} + t`, `a ∈ 1/2 + ℤ`: the flip interchanges the coordinates of `B` up to sign.
-/
import WabLean.P9TypeIII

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

lemma inJ1_eq {j0 : ℤ} {B : ℤ →₀ ℂ} (h : InJ j0 1 B) : B = single j0 (B j0) := by
  ext N; rw [single_apply]
  split_ifs with hN
  · rw [hN]
  · by_contra h'; have := h N h'; omega

lemma inJ2_ext {j0 : ℤ} {B Y : ℤ →₀ ℂ} (hB : InJ j0 2 B) (hY : InJ j0 2 Y) (h0 : B j0 = Y j0)
    (h1 : B (j0 + 1) = Y (j0 + 1)) : B = Y := by
  ext N
  by_cases e0 : N = j0
  · rw [e0, h0]
  by_cases e1 : N = j0 + 1
  · rw [e1, h1]
  have z1 : B N = 0 := by by_contra h'; have := hB N h'; omega
  have z2 : Y N = 0 := by by_contra h'; have := hY N h'; omega
  rw [z1, z2]

/-! ### (1) `A = 1 + t` -/

lemma hasWin_1t : HasWin (single 0 1 + single 1 1) 0 1 := by
  refine ⟨by simp, by simp, fun j hj => ?_⟩
  simp only [Finsupp.add_apply, single_apply] at hj
  split_ifs at hj with h1 h2 <;> first | omega | simp at hj

/-- Example ex:typeIII (1): for `A = 1 + t` (`d = 1`, `g = 1`, `H_A^- = ∅`) and an admissible
`J = {j₀}`, every `W_{(1+t,B)}` is isomorphic to `W_{(1+t,0)}` or `W_{(1+t,t^{j₀})}`, and these two
are not isomorphic. -/
theorem exIII_1 (a : ℂ) (AD : AutDescr a) (j0 : ℤ) (hJ : Admissible a j0 1) :
    (∀ B, IsoP a (-1) (Wu (single 0 1 + single 1 1) B) (Wu (single 0 1 + single 1 1) 0) ∨
      IsoP a (-1) (Wu (single 0 1 + single 1 1) B) (Wu (single 0 1 + single 1 1) (single j0 1))) ∧
    ¬ IsoP a (-1) (Wu (single 0 1 + single 1 1) 0) (Wu (single 0 1 + single 1 1) (single j0 1)) ∧
    (single 0 1 + single 1 1 : ℤ →₀ ℂ).support.gcd id = 1 ∧
    ∀ γ : ℂ, ((-1:ℤ):ℂ) • phiE (-1) γ (single 0 1 + single 1 1) ≠ single 0 1 + single 1 1 := by
  set A : ℤ →₀ ℂ := single 0 1 + single 1 1
  refine ⟨fun B => ?_, fun h => ?_, ?_, fun γ h => ?_⟩
  · have h1 := typeIII_A a A 0 1 j0 hasWin_1t le_rfl hJ B
    obtain ⟨hP, -⟩ := piJ_spec a A 0 1 j0 hasWin_1t le_rfl hJ B
    rw [inJ1_eq hP] at h1
    set c := piJ a A j0 1 B j0
    by_cases hc : c = 0
    · left; rw [hc, single_zero] at h1; exact h1
    · right
      refine isoP_trans h1 (iso_Wu_of a _ _ _ _ ⟨0, 1, 0, 1, c⁻¹, Or.inl rfl, one_ne_zero, inv_ne_zero hc,
        by simp, by rw [Int.cast_one, one_smul, phiE_one], ?_⟩)
      rw [lmul_zero_right, map_zero, sub_zero, phiE_one, shiftL_zero, smul_single, smul_eq_mul,
        inv_mul_cancel₀ hc]
  · have := (typeIII_zero a AD A 0 1 j0 hasWin_1t le_rfl hJ (single j0 1)
      (fun j hj => by by_contra hc; apply hj; rw [single_apply, if_neg (by omega)])).1 h
    simpa using congrArg (fun Y : ℤ →₀ ℂ => Y j0) this
  · have hs : A.support = {0, 1} := by
      ext j; simp only [A, Finsupp.mem_support_iff, Finsupp.add_apply, single_apply, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs with h1 h2 <;> simp_all <;> omega
    rw [hs]; decide
  · have := congrArg (fun Y : ℤ →₀ ℂ => Y 1) h
    simp only [A, Finsupp.smul_apply, map_add, phiE_single, Finsupp.add_apply, single_apply] at this
    norm_num at this

/-! ### (2) `A = 1 + t²`, `a ∉ ℤ` -/

lemma hasWin_1t2 : HasWin (single 0 1 + single 2 1) 0 2 := by
  refine ⟨by simp, by simp, fun j hj => ?_⟩
  simp only [Finsupp.add_apply, single_apply] at hj
  split_ifs at hj with h1 h2 <;> first | omega | simp at hj

lemma sq_eq_one_cases (γ : ℂ) (h : γ ^ 2 = 1) : γ = 1 ∨ γ = -1 := by
  have : (γ - 1) * (γ + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- Example ex:typeIII (2): `A = 1 + t²`, `a ∉ ℤ`, `J = {0,1}` (`g = 2`, `H_A^+ = {±1}`, `H_A^- = ∅`):
`W_{(A,β₀+β₁t)} ≅ W_{(A,β₀'+β₁'t)}` iff `(β₀',β₁') = μ(β₀, ±β₁)`; so the classes are `B = 0` and
`[β₀:β₁] ∈ P¹` modulo `[β₀:β₁] ~ [β₀:-β₁]`. -/
theorem exIII_2 (a : ℂ) (AD : AutDescr a) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (B B' : ℤ →₀ ℂ)
    (hB : InJ 0 2 B) (hB' : InJ 0 2 B') :
    IsoP a (-1) (Wu (single 0 1 + single 2 1) B) (Wu (single 0 1 + single 2 1) B') ↔
      ∃ μ σ : ℂ, μ ≠ 0 ∧ (σ = 1 ∨ σ = -1) ∧ B' 0 = μ * B 0 ∧ B' 1 = σ * μ * B 1 := by
  set A : ℤ →₀ ℂ := single 0 1 + single 2 1
  have hJ : Admissible a 0 2 := fun n hn => absurd hn (ha n)
  rw [typeIII_C a AD A 0 2 0 hasWin_1t2 (by norm_num) hJ B B' hB hB']
  have hplus : ∀ γ : ℂ, γ ≠ 0 → (phiE 1 γ A = A ↔ γ ^ 2 = 1) := by
    intro γ hγ
    constructor
    · intro h
      have := congrArg (fun Y : ℤ →₀ ℂ => Y 2) h
      simp only [phiE1_apply, A, Finsupp.add_apply, single_apply] at this
      norm_num at this
      first | exact_mod_cast this | (rcases this with h | h <;> rw [h] <;> norm_num)
    · intro h; ext j
      rw [phiE1_apply]
      simp only [A, Finsupp.add_apply, single_apply]
      split_ifs with h1 h2 <;> subst_vars <;> simp_all
  constructor
  · rintro (⟨γ, μ, hγ, hμ, hA, rfl⟩ | ⟨s, -, γ, μ, hγ, -, hA, -⟩)
    · have h2 := (hplus γ hγ).1 hA
      refine ⟨μ, γ, hμ, sq_eq_one_cases γ h2, ?_, ?_⟩
      · simp [phiE1_apply]
      · simp [phiE1_apply]; ring
    · exfalso
      rw [lem_HA_minus] at hA
      have := hA 0
      simp [A] at this; norm_num at this
  · rintro ⟨μ, σ, hμ, hσ, h0, h1⟩
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    refine Or.inl ⟨σ, μ, hσ0, hμ, (hplus σ hσ0).2 (by rcases hσ with rfl | rfl <;> norm_num),
      inJ2_ext hB' (inJ_phi hB σ μ) ?_ ?_⟩
    · simp [phiE1_apply, h0]
    · simp [phiE1_apply, h1]; ring

/-! ### (3) `A = t^{-1} + t`, `a ∈ 1/2 + ℤ` -/

lemma hasWin_m1t : HasWin (single (-1) 1 + single 1 1) (-1) 2 := by
  refine ⟨by simp, by simp, fun j hj => ?_⟩
  simp only [Finsupp.add_apply, single_apply] at hj
  split_ifs at hj with h1 h2 <;> first | omega | simp at hj

lemma neg_one_zpow_sq (n : ℤ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num)]; exact Even.neg_one_zpow ⟨n, rfl⟩

lemma neg_one_zpow_succ (n : ℤ) : (-1 : ℂ) ^ (n + 1) = -(-1) ^ n := by
  rw [zpow_add₀ (by norm_num), zpow_one, mul_neg_one]

/-- Example ex:typeIII (3): `A = t^{-1} + t`, `a ∈ 1/2 + ℤ` (`s = -2a = 2j₀ + 1`), `J = {j₀, j₀+1}`
(`g = 1`, `H_A^+ = {1}`, `H_A^- = {-1}`): `W_{(A,B)} ≅ W_{(A,B')}` iff `B' = μB`, or `B'` is obtained
from `B` by interchanging the two coordinates up to sign: `β'_{j₀} = μβ_{j₀+1}`, `β'_{j₀+1} = -μβ_{j₀}`. -/
theorem exIII_3 (a : ℂ) (AD : AutDescr a) (j0 : ℤ) (hs : ((2 * j0 + 1 : ℤ) : ℂ) = -2 * a)
    (B B' : ℤ →₀ ℂ) (hB : InJ j0 2 B) (hB' : InJ j0 2 B') :
    IsoP a (-1) (Wu (single (-1) 1 + single 1 1) B) (Wu (single (-1) 1 + single 1 1) B') ↔
      ∃ μ : ℂ, μ ≠ 0 ∧ ((B' j0 = μ * B j0 ∧ B' (j0 + 1) = μ * B (j0 + 1)) ∨
        (B' j0 = μ * B (j0 + 1) ∧ B' (j0 + 1) = -μ * B j0)) := by
  set A : ℤ →₀ ℂ := single (-1) 1 + single 1 1
  set s : ℤ := 2 * j0 + 1
  have hfl := fun γ μ => flip_A a s hs ⟨j0, rfl⟩ A (-1) 2 j0 hasWin_m1t (by norm_num) (by omega) γ μ B hB
  have hJ : Admissible a j0 2 := (hfl 1 1).2.1
  rw [typeIII_C a AD A (-1) 2 j0 hasWin_m1t (by norm_num) hJ B B' hB hB']
  have hplus : ∀ γ : ℂ, γ ≠ 0 → phiE 1 γ A = A → γ = 1 := by
    intro γ hγ h
    have := congrArg (fun Y : ℤ →₀ ℂ => Y 1) h
    simp only [phiE1_apply, A, Finsupp.add_apply, single_apply] at this
    norm_num at this; exact this
  have hminus : ∀ γ : ℂ, ((-1:ℤ):ℂ) • phiE (-1) γ A = A → γ = -1 := by
    intro γ h
    rw [lem_HA_minus] at h
    have := h 1
    simp only [A, Finsupp.add_apply, single_apply] at this
    norm_num at this
    rw [← inv_inv γ, show γ⁻¹ = -1 by linear_combination this]; norm_num
  constructor
  · rintro (⟨γ, μ, hγ, hμ, hA, rfl⟩ | ⟨s', hs', γ, μ, hγ, hμ, hA, rfl⟩)
    · obtain rfl := hplus γ hγ hA
      exact ⟨μ, hμ, Or.inl ⟨by simp [phiE_one], by simp [phiE_one]⟩⟩
    · obtain rfl := hminus γ hA
      have es : s' = s := by exact_mod_cast (show (s':ℂ) = s by rw [hs', hs])
      subst es
      obtain ⟨-, -, hpi, hc⟩ := hfl (-1) μ
      rw [hpi]
      refine ⟨μ * (-1) ^ (j0 + 1), mul_ne_zero hμ (zpow_ne_zero _ (by norm_num)), Or.inr ⟨?_, ?_⟩⟩
      · rw [hc, show s - j0 = j0 + 1 by omega]
      · rw [hc, show s - (j0 + 1) = j0 by omega, neg_one_zpow_succ]; ring
  · rintro ⟨μ, hμ, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · refine Or.inl ⟨1, μ, one_ne_zero, hμ, phiE_one A, ?_⟩
      rw [phiE_one]
      exact inJ2_ext hB' (inJ_smul hB μ) (by simp [h0]) (by simp [h1])
    · have hA : ((-1:ℤ):ℂ) • phiE (-1) (-1) A = A := by
        rw [lem_HA_minus]; intro j
        simp only [A, Finsupp.add_apply, single_apply]
        split_ifs <;> subst_vars <;> first | (exfalso; omega) | norm_num | simp [zpow_neg]
      set μ' := μ * (-1) ^ (j0 + 1)
      have hμ' : μ' ≠ 0 := mul_ne_zero hμ (zpow_ne_zero _ (by norm_num))
      obtain ⟨-, -, hpi, hc⟩ := hfl (-1) μ'
      refine Or.inr ⟨s, hs, -1, μ', by norm_num, hμ', hA, ?_⟩
      rw [hpi]
      have hXJ : InJ j0 2 (shiftL s (μ' • phiE (-1) (-1) B)) := by
        have := (piJ_spec a A (-1) 2 j0 hasWin_m1t (by norm_num) hJ (shiftL s (μ' • phiE (-1) (-1) B))).1
        rwa [hpi] at this
      refine inJ2_ext hB' hXJ ?_ ?_
      · rw [hc, show s - j0 = j0 + 1 by omega, h0]
        simp only [μ']
        linear_combination (-(μ * B (j0 + 1))) * neg_one_zpow_sq (j0 + 1)
      · rw [hc, show s - (j0 + 1) = j0 by omega, h1]
        simp only [μ']
        rw [neg_one_zpow_succ]
        linear_combination (μ * B j0) * neg_one_zpow_sq j0

end Wab
