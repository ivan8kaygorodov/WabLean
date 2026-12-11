/-
  PART 9, §3: Theorem thm:normalB — normal forms of `⋄_B` (`·_B` for `b ≠ 1`, `⋆_B` for `b = 1`).
  First as statements about the action (eq:B-act) on Laurent polynomials, then for isomorphism
  classes of algebras (the "only if" parts use `HAutG a b`).
-/
import WabLean.P9Iso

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

/-- the width `wid(B) = deg⁺B - deg⁻B` -/
noncomputable def wid (B : ℤ →₀ ℂ) : ℤ := dtop B - dbot B

lemma dtop_eq_of (R : ℤ →₀ ℂ) (n : ℤ) (h1 : R n ≠ 0) (h2 : ∀ j, R j ≠ 0 → j ≤ n) : dtop R = n := by
  have hR : R ≠ 0 := fun h => h1 (by simp [h])
  obtain ⟨t1, t2⟩ := dtop_spec R hR
  exact le_antisymm (h2 _ t1) (t2 _ h1)

lemma dbot_eq_of (R : ℤ →₀ ℂ) (n : ℤ) (h1 : R n ≠ 0) (h2 : ∀ j, R j ≠ 0 → n ≤ j) : dbot R = n := by
  have hR : R ≠ 0 := fun h => h1 (by simp [h])
  obtain ⟨t1, t2⟩ := dbot_spec R hR
  exact le_antisymm (t2 _ h1) (h2 _ t1)

/-- `B_{p,β} = t^p(1 + β₁t + … + β_{d-1}t^{d-1} + t^d)`: support in `[p, p+d]`, extreme coefficients `1`.
For `d = 0` this is `t^p`. -/
def IsNF (p d : ℤ) (B : ℤ →₀ ℂ) : Prop :=
  (∀ j, B j ≠ 0 → p ≤ j ∧ j ≤ p + d) ∧ B p = 1 ∧ B (p + d) = 1

lemma IsNF.ne_zero {p d : ℤ} {B : ℤ →₀ ℂ} (h : IsNF p d B) : B ≠ 0 := by
  intro h0; have := h.2.1; rw [h0] at this; simp at this

lemma IsNF.dbot {p d : ℤ} {B : ℤ →₀ ℂ} (h : IsNF p d B) : dbot B = p :=
  dbot_eq_of B p (by rw [h.2.1]; exact one_ne_zero) (fun j hj => (h.1 j hj).1)

lemma IsNF.wid_eq {p d : ℤ} {B : ℤ →₀ ℂ} (hd : 0 ≤ d) (h : IsNF p d B) : wid B = d := by
  have := dtop_eq_of B (p + d) (by rw [h.2.2]; exact one_ne_zero) (fun j hj => (h.1 j hj).2)
  unfold Wab.wid; rw [this, h.dbot]; ring

lemma isNF_zero_iff (p : ℤ) (B : ℤ →₀ ℂ) : IsNF p 0 B ↔ B = single p 1 := by
  constructor
  · rintro ⟨h1, h2, -⟩; ext j
    by_cases hj : j = p
    · subst hj; simp [h2]
    · rw [single_apply, if_neg (Ne.symm hj)]; by_contra h; have := h1 j h; omega
  · rintro rfl; refine ⟨fun j hj => ?_, by simp, by simp⟩
    by_contra h; apply hj; rw [single_apply, if_neg]; omega

/-! ### The action in coordinates -/

lemma bact_coef (a : ℂ) (B B' : ℤ →₀ ℂ) (h : BAct a B B') :
    ∃ (γ μ : ℂ), γ ≠ 0 ∧ μ ≠ 0 ∧
      ((∀ N, B' N = μ * γ ^ N * B N) ∨
       ∃ s : ℤ, (s:ℂ) = -2 * a ∧ ∀ N, B' N = μ * γ ^ (s - N) * B (s - N)) := by
  obtain ⟨ε, s, γ, μ, hε, hγ, hμ, hs, rfl⟩ := (BAct_iff a B B').1 h
  refine ⟨γ, μ, hγ, hμ, ?_⟩
  rcases admP_cases a ε s hε hs with ⟨rfl, rfl⟩ | ⟨rfl, hs'⟩
  · left; intro N; rw [act_apply 1 0 (Or.inl rfl)]; simp
  · right; refine ⟨s, hs', fun N => ?_⟩
    rw [act_apply (-1) s (Or.inr rfl), show -1 * (N - s) = s - N by ring]

lemma bact_of_plus (a : ℂ) (B B' : ℤ →₀ ℂ) (γ μ : ℂ) (hγ : γ ≠ 0) (hμ : μ ≠ 0)
    (h : ∀ N, B' N = μ * γ ^ N * B N) : BAct a B B' := by
  refine (BAct_iff a B B').2 ⟨1, 0, γ, μ, Or.inl rfl, hγ, hμ, by simp, ?_⟩
  ext N; rw [h, act_apply 1 0 (Or.inl rfl)]; simp

lemma bact_of_minus (a : ℂ) (B B' : ℤ →₀ ℂ) (s : ℤ) (hs : (s:ℂ) = -2 * a) (γ μ : ℂ) (hγ : γ ≠ 0)
    (hμ : μ ≠ 0) (h : ∀ N, B' N = μ * γ ^ (s - N) * B (s - N)) : BAct a B B' := by
  refine (BAct_iff a B B').2 ⟨-1, s, γ, μ, Or.inr rfl, hγ, hμ, by rw [hs]; push_cast; ring, ?_⟩
  ext N; rw [h, act_apply (-1) s (Or.inr rfl), show -1 * (N - s) = s - N by ring]

lemma coef_ne (γ μ : ℂ) (hγ : γ ≠ 0) (hμ : μ ≠ 0) (n : ℤ) (x : ℂ) : μ * γ ^ n * x ≠ 0 ↔ x ≠ 0 :=
  ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero (mul_ne_zero hμ (zpow_ne_zero _ hγ)) h⟩

/-! ### The width is an invariant -/

/-- Theorem thm:normalB: the width is invariant under the action (eq:B-act). -/
theorem bact_wid (a : ℂ) (B B' : ℤ →₀ ℂ) (hB : B ≠ 0) (h : BAct a B B') : B' ≠ 0 ∧ wid B' = wid B := by
  obtain ⟨γ, μ, hγ, hμ, hc⟩ := bact_coef a B B' h
  obtain ⟨t1, t2⟩ := dtop_spec B hB
  obtain ⟨b1, b2⟩ := dbot_spec B hB
  rcases hc with hc | ⟨s, -, hc⟩
  · have e1 : dtop B' = dtop B := dtop_eq_of B' _ (by rw [hc]; exact (coef_ne γ μ hγ hμ _ _).2 t1)
      (fun j hj => t2 j ((coef_ne γ μ hγ hμ _ _).1 (by rw [← hc]; exact hj)))
    have e2 : dbot B' = dbot B := dbot_eq_of B' _ (by rw [hc]; exact (coef_ne γ μ hγ hμ _ _).2 b1)
      (fun j hj => b2 j ((coef_ne γ μ hγ hμ _ _).1 (by rw [← hc]; exact hj)))
    refine ⟨fun h0 => ?_, by unfold wid; rw [e1, e2]⟩
    have := hc (dtop B); rw [h0, Finsupp.coe_zero, Pi.zero_apply] at this
    exact (coef_ne γ μ hγ hμ _ _).2 t1 this.symm
  · have e1 : dtop B' = s - dbot B := dtop_eq_of B' _
      (by rw [hc, show s - (s - dbot B) = dbot B by ring]; exact (coef_ne γ μ hγ hμ _ _).2 b1)
      (fun j hj => by have := b2 _ ((coef_ne γ μ hγ hμ _ _).1 (by rw [← hc]; exact hj)); omega)
    have e2 : dbot B' = s - dtop B := dbot_eq_of B' _
      (by rw [hc, show s - (s - dtop B) = dtop B by ring]; exact (coef_ne γ μ hγ hμ _ _).2 t1)
      (fun j hj => by have := t2 _ ((coef_ne γ μ hγ hμ _ _).1 (by rw [← hc]; exact hj)); omega)
    refine ⟨fun h0 => ?_, by unfold wid; rw [e1, e2]; ring⟩
    have := hc (s - dtop B); rw [h0, show s - (s - dtop B) = dtop B by ring, Finsupp.coe_zero, Pi.zero_apply] at this
    exact (coef_ne γ μ hγ hμ _ _).2 t1 this.symm

/-! ### (A): width `0` -/

/-- Theorem thm:normalB (A), first part: `βt^p ~ t^p`. -/
theorem normalB_A_exists (a : ℂ) (B : ℤ →₀ ℂ) (hB : B ≠ 0) (hw : wid B = 0) :
    BAct a B (single (dbot B) 1) := by
  obtain ⟨t1, t2⟩ := dtop_spec B hB
  obtain ⟨b1, b2⟩ := dbot_spec B hB
  have supp : ∀ j, B j ≠ 0 → j = dbot B := by
    intro j hj; have := t2 j hj; have := b2 j hj; unfold wid at hw; omega
  refine bact_of_plus a B _ 1 (B (dbot B))⁻¹ one_ne_zero (inv_ne_zero b1) (fun N => ?_)
  rw [one_zpow, mul_one, single_apply]
  split_ifs with h
  · subst h; field_simp
  · have : B N = 0 := by by_contra h'; exact h (supp N h').symm
    rw [this, mul_zero]

/-- Theorem thm:normalB (A), second part: `t^j ~ t^{j'}` iff `j' = j`, or `2a ∈ ℤ` and
`j' = -2a - j`. -/
theorem normalB_A_iff (a : ℂ) (j j' : ℤ) :
    BAct a (single j 1) (single j' 1) ↔ j' = j ∨ (j':ℂ) = -2 * a - j := by
  constructor
  · intro h
    obtain ⟨γ, μ, hγ, hμ, hc⟩ := bact_coef a _ _ h
    rcases hc with hc | ⟨s, hs, hc⟩
    · left
      have := hc j'; rw [single_apply, if_pos rfl] at this
      by_contra hne
      rw [single_apply, if_neg (Ne.symm hne), mul_zero] at this; exact one_ne_zero this
    · right
      have := hc j'; rw [single_apply, if_pos rfl] at this
      by_cases he : j = s - j'
      · have : (j':ℂ) = s - j := by rw [he]; push_cast; ring
        rw [this, hs]
      · rw [single_apply, if_neg he, mul_zero] at this; exact absurd this one_ne_zero
  · rintro (rfl | h)
    · exact bact_of_plus a _ _ 1 1 one_ne_zero one_ne_zero (fun N => by simp)
    · refine bact_of_minus a _ _ (j' + j) (by push_cast; rw [h]; ring) 1 1 one_ne_zero one_ne_zero
        (fun N => ?_)
      simp only [one_zpow, one_mul, single_apply]
      congr 1; apply propext; omega

/-! ### (B): width `d ≥ 1` -/

lemma exists_zpow_eq (d : ℤ) (hd : 1 ≤ d) (x : ℂ) (hx : x ≠ 0) : ∃ γ : ℂ, γ ≠ 0 ∧ γ ^ d = x := by
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < d.toNat by omega)
  refine ⟨γ, fun h0 => hx (by rw [← hγ, h0, zero_pow (by omega)]), ?_⟩
  rw [show d = ((d.toNat : ℕ) : ℤ) by omega, zpow_natCast, hγ]

/-- Theorem thm:normalB (B), first part: every `B` of width `d ≥ 1` is equivalent to some `B_{p,β}`,
`p = deg⁻B`. -/
theorem normalB_B_exists (a : ℂ) (B : ℤ →₀ ℂ) (hB : B ≠ 0) (hd : 1 ≤ wid B) :
    ∃ B', IsNF (dbot B) (wid B) B' ∧ BAct a B B' := by
  obtain ⟨t1, t2⟩ := dtop_spec B hB
  obtain ⟨b1, b2⟩ := dbot_spec B hB
  set p := dbot B
  set d := wid B
  have hq : dtop B = p + d := by simp only [d, wid, p]; ring
  obtain ⟨γ, hγ, hγd⟩ := exists_zpow_eq d hd (B p / B (p + d)) (div_ne_zero b1 (by rw [← hq]; exact t1))
  set μ := (B p * γ ^ p)⁻¹
  have hμ : μ ≠ 0 := inv_ne_zero (mul_ne_zero b1 (zpow_ne_zero _ hγ))
  set B' : ℤ →₀ ℂ := shiftL 0 (μ • phiE 1 γ B)
  have hc : ∀ N, B' N = μ * γ ^ N * B N := fun N => by
    simp only [B']; rw [act_apply 1 0 (Or.inl rfl)]; simp
  refine ⟨B', ⟨fun j hj => ?_, ?_, ?_⟩, bact_of_plus a B B' γ μ hγ hμ hc⟩
  · have := (coef_ne γ μ hγ hμ _ _).1 (by rw [← hc]; exact hj)
    exact ⟨b2 j this, hq ▸ t2 j this⟩
  · rw [hc]; simp only [μ]; field_simp
  · rw [hc, zpow_add₀ hγ, hγd]; simp only [μ]
    have : B (p + d) ≠ 0 := by rw [← hq]; exact t1
    field_simp

/-- Theorem thm:normalB (B), second part: `B_{p,β} ~ B_{p',β'}` (both of width `d ≥ 1`) iff for some
`ζ ∈ U_d` either `p' = p` and `β'_i = ζ^iβ_i`, or `2a ∈ ℤ`, `p' = -2a - p - d` and `β'_i = ζ^iβ_{d-i}`. -/
theorem normalB_B_iff (a : ℂ) (p p' d : ℤ) (hd : 1 ≤ d) (B B' : ℤ →₀ ℂ) (hN : IsNF p d B)
    (hN' : IsNF p' d B') :
    BAct a B B' ↔ ∃ ζ : ℂ, ζ ^ d = 1 ∧
      ((p' = p ∧ ∀ i, B' (p + i) = ζ ^ i * B (p + i)) ∨
       ((p':ℂ) = -2 * a - p - d ∧ ∀ i, B' (p' + i) = ζ ^ i * B (p + d - i))) := by
  obtain ⟨hs1, hp1, hq1⟩ := hN
  obtain ⟨hs2, hp2, hq2⟩ := hN'
  constructor
  · intro h
    obtain ⟨γ, μ, hγ, hμ, hc⟩ := bact_coef a B B' h
    rcases hc with hc | ⟨s, hs, hc⟩
    · have e1 : p' = p := by
        have u1 := hs1 p' ((coef_ne γ μ hγ hμ p' _).1 (by rw [← hc, hp2]; exact one_ne_zero))
        have u2 := hs2 p (by rw [hc]; exact (coef_ne γ μ hγ hμ p _).2 (by rw [hp1]; exact one_ne_zero))
        omega
      subst e1
      have m1 : μ * γ ^ p' = 1 := by have := hc p'; rw [hp2, hp1, mul_one] at this; exact this.symm
      have m2 : μ * γ ^ (p' + d) = 1 := by have := hc (p' + d); rw [hq2, hq1, mul_one] at this; exact this.symm
      have gd : γ ^ d = 1 := by
        rw [zpow_add₀ hγ, ← mul_assoc, m1, one_mul] at m2; exact m2
      refine ⟨γ, gd, Or.inl ⟨rfl, fun i => ?_⟩⟩
      rw [hc, zpow_add₀ hγ, ← mul_assoc, m1, one_mul]
    · have e1 : s = p' + p + d := by
        have u1 := hs1 _ ((coef_ne γ μ hγ hμ _ _).1 (by rw [← hc, hp2]; exact one_ne_zero))
        have u2 := hs1 _ ((coef_ne γ μ hγ hμ _ _).1 (by rw [← hc, hq2]; exact one_ne_zero))
        omega
      have c : ∀ i, B' (p' + i) = μ * γ ^ (p + d - i) * B (p + d - i) := fun i => by
        rw [hc, show s - (p' + i) = p + d - i by omega]
      have m1 : μ * γ ^ (p + d) = 1 := by
        have := c 0; rw [add_zero, hp2, sub_zero, hq1, mul_one] at this; exact this.symm
      have m2 : μ * γ ^ p = 1 := by
        have := c d; rw [hq2, show p + d - d = p by ring, hp1, mul_one] at this; exact this.symm
      have gd : γ ^ d = 1 := by
        rw [zpow_add₀ hγ, ← mul_assoc, m2, one_mul] at m1; exact m1
      refine ⟨γ⁻¹, by rw [inv_zpow, gd, inv_one], Or.inr ⟨?_, fun i => ?_⟩⟩
      · have : (p':ℂ) = s - p - d := by rw [e1]; push_cast; ring
        rw [this, hs]
      · rw [c, show p + d - i = (p + d) + (-i) by ring, zpow_add₀ hγ, ← mul_assoc, m1, one_mul,
          inv_zpow', zpow_neg]
  · rintro ⟨ζ, hζ, h | h⟩
    · have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_zpow d (by omega)] at hζ; exact zero_ne_one hζ
      obtain ⟨rfl, h⟩ := h
      refine bact_of_plus a B B' ζ (ζ ^ (-p')) hζ0 (zpow_ne_zero _ hζ0) (fun N => ?_)
      have := h (N - p'); rw [show p' + (N - p') = N by ring] at this
      rw [this, ← zpow_add₀ hζ0, show -p' + N = N - p' by ring]
    · have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_zpow d (by omega)] at hζ; exact zero_ne_one hζ
      obtain ⟨hp, h⟩ := h
      refine bact_of_minus a B B' (p' + p + d) (by push_cast; rw [hp]; ring) ζ⁻¹ (ζ ^ (p + d))
        (inv_ne_zero hζ0) (zpow_ne_zero _ hζ0) (fun N => ?_)
      have := h (N - p'); rw [show p' + (N - p') = N by ring] at this
      rw [this, show p' + p + d - N = p + d - (N - p') by ring, inv_zpow', ← zpow_add₀ hζ0]
      congr 2; ring

/-! ### Theorem thm:normalB for isomorphism classes -/

/-- the zero product is isomorphic only to itself: `B ~ 0` forces `B = 0`. -/
theorem bact_zero (a : ℂ) (B : ℤ →₀ ℂ) (h : BAct a 0 B) : B = 0 := by
  obtain ⟨ε, s, γ, μ, -, -, -, -, rfl⟩ := (BAct_iff a 0 B).1 h
  simp [shiftL]

/-- Theorem thm:normalB, for the algebras `(W(a,b), ⋄_B)`:
(W) the width is an isomorphism invariant; (A) `βt^p` gives the algebra of `t^p`, and the algebras of
`t^j`, `t^{j'}` are isomorphic iff `j' = j` or `j' = -2a - j`; (B) every `B` of width `d ≥ 1` gives the
algebra of some `B_{p,β}`, and `B_{p,β}`, `B_{p',β'}` give isomorphic algebras iff the condition with
`ζ ∈ U_d` holds. The existence statements need no hypothesis; the rest uses `HAutG a b`. -/
theorem thm_normalB (a b : ℂ) (HAut : HAutG a b) :
    (∀ B B', B ≠ 0 → IsoP a b (diaB a b B) (diaB a b B') → wid B' = wid B) ∧
    (∀ B, B ≠ 0 → wid B = 0 → IsoP a b (diaB a b B) (diaB a b (single (dbot B) 1))) ∧
    (∀ j j' : ℤ, IsoP a b (diaB a b (single j 1)) (diaB a b (single j' 1)) ↔
        j' = j ∨ (j':ℂ) = -2 * a - j) ∧
    (∀ B, B ≠ 0 → 1 ≤ wid B → ∃ B', IsNF (dbot B) (wid B) B' ∧ IsoP a b (diaB a b B) (diaB a b B')) ∧
    (∀ (p p' d : ℤ) (B B' : ℤ →₀ ℂ), 1 ≤ d → IsNF p d B → IsNF p' d B' →
      (IsoP a b (diaB a b B) (diaB a b B') ↔ ∃ ζ : ℂ, ζ ^ d = 1 ∧
        ((p' = p ∧ ∀ i, B' (p + i) = ζ ^ i * B (p + i)) ∨
         ((p':ℂ) = -2 * a - p - d ∧ ∀ i, B' (p' + i) = ζ ^ i * B (p + d - i))))) := by
  refine ⟨fun B B' hB h => (bact_wid a B B' hB ((iso_diaB_iff a b HAut B B').1 h)).2,
    fun B hB hw => iso_diaB_of a b _ _ (normalB_A_exists a B hB hw),
    fun j j' => (iso_diaB_iff a b HAut _ _).trans (normalB_A_iff a j j'),
    fun B hB hd => ?_,
    fun p p' d B B' hd hN hN' => (iso_diaB_iff a b HAut _ _).trans (normalB_B_iff a p p' d hd B B' hN hN')⟩
  obtain ⟨B', h1, h2⟩ := normalB_B_exists a B hB hd
  exact ⟨B', h1, iso_diaB_of a b _ _ h2⟩

end Wab
