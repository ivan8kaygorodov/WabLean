/-
  PART 9, §3: Theorem thm:typeIII (`b = -1`, `wid(A) = d ≥ 1`) and Proposition prop:flip.
  `π_J` is the projection `ℂ[t^{±1}] → ℂ[t^{±1}]_J` along `D_a(Aℂ[t^{±1}])` (Lemma lem:window).
  Uniqueness statements use `AutDescr a` (Corollary cor:LieAut).
-/
import WabLean.P9Monomial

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

/-! ### The projection `π_J` -/

open Classical in
/-- `π_J(B)`: the element of `ℂ[t^{±1}]_J` congruent to `B` modulo `D_a(Aℂ[t^{±1}])`. -/
noncomputable def piJ (a : ℂ) (A : ℤ →₀ ℂ) (j0 d : ℤ) (B : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  if h : ∃ k, InJ j0 d (B - DL a (lmul k A)) then B - DL a (lmul h.choose A) else 0

lemma piJ_spec (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B : ℤ →₀ ℂ) :
    InJ j0 d (piJ a A j0 d B) ∧ ∃ k, piJ a A j0 d B = B - DL a (lmul k A) := by
  have h : ∃ k, InJ j0 d (B - DL a (lmul k A)) := window_exists a A m0 d j0 hA hd hJ B
  unfold piJ; rw [dif_pos h]; exact ⟨h.choose_spec, h.choose, rfl⟩

/-- `π_J(B)` is the unique element of `ℂ[t^{±1}]_J` congruent to `B` modulo `D_a(Aℂ[t^{±1}])`. -/
lemma piJ_unique (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B X k : ℤ →₀ ℂ) (hX : InJ j0 d X) (h : X = B - DL a (lmul k A)) :
    piJ a A j0 d B = X := by
  obtain ⟨h1, k', hk'⟩ := piJ_spec a A m0 d j0 hA hd hJ B
  obtain ⟨k0, -, hu⟩ := lem_window a A m0 d j0 hA hd hJ B
  have e1 : k = k0 := hu k (by show InJ j0 d _; rw [← h]; exact hX)
  have e2 : k' = k0 := hu k' (by show InJ j0 d _; rw [← hk']; exact h1)
  rw [hk', h, e1, e2]

lemma piJ_of_inJ (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B : ℤ →₀ ℂ) (hB : InJ j0 d B) : piJ a A j0 d B = B :=
  piJ_unique a A m0 d j0 hA hd hJ B B 0 hB (by simp [lmul_zero_left])

lemma inJ_add {j0 d : ℤ} {B B' : ℤ →₀ ℂ} (h : InJ j0 d B) (h' : InJ j0 d B') : InJ j0 d (B + B') := by
  intro j hj
  by_cases hB : B j = 0
  · apply h' j; intro hc; apply hj; simp [hB, hc]
  · exact h j hB

lemma inJ_smul {j0 d : ℤ} {B : ℤ →₀ ℂ} (h : InJ j0 d B) (c : ℂ) : InJ j0 d (c • B) := by
  intro j hj; apply h j; intro h0; apply hj; simp [h0]

/-- `π_J` is linear (the action of `G_A` on `ℂ[t^{±1}]_J` is linear). -/
lemma piJ_add (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B B' : ℤ →₀ ℂ) :
    piJ a A j0 d (B + B') = piJ a A j0 d B + piJ a A j0 d B' := by
  obtain ⟨h1, k, hk⟩ := piJ_spec a A m0 d j0 hA hd hJ B
  obtain ⟨h1', k', hk'⟩ := piJ_spec a A m0 d j0 hA hd hJ B'
  refine piJ_unique a A m0 d j0 hA hd hJ _ _ (k + k') (inJ_add h1 h1') ?_
  rw [hk, hk', lmul_add_left, map_add]; abel

lemma piJ_smul (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (c : ℂ) (B : ℤ →₀ ℂ) : piJ a A j0 d (c • B) = c • piJ a A j0 d B := by
  obtain ⟨h1, k, hk⟩ := piJ_spec a A m0 d j0 hA hd hJ B
  refine piJ_unique a A m0 d j0 hA hd hJ _ _ (c • k) (inJ_smul h1 c) ?_
  rw [hk, lmul_smul_left, map_smul, smul_sub]

lemma hasWin_phi (A : ℤ →₀ ℂ) (m0 d : ℤ) (hA : HasWin A m0 d) (γ : ℂ) (hγ : γ ≠ 0) :
    HasWin (phiE 1 γ A) m0 d := by
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨?_, ?_, fun j hj => h3 j ?_⟩
  · rw [phiE1_apply]; exact mul_ne_zero (zpow_ne_zero _ hγ) h1
  · rw [phiE1_apply]; exact mul_ne_zero (zpow_ne_zero _ hγ) h2
  · intro h0; apply hj; rw [phiE1_apply, h0, mul_zero]

/-! ### Theorem thm:typeIII -/

/-- Theorem thm:typeIII (A): `W_{(A,B)} ≅ W_{(A,π_J(B))}`, and `π_J(B)` is the unique element of
`ℂ[t^{±1}]_J` congruent to `B` (see `piJ_unique`). -/
theorem typeIII_A (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B : ℤ →₀ ℂ) :
    IsoP a (-1) (Wu A B) (Wu A (piJ a A j0 d B)) := by
  obtain ⟨-, k, hk⟩ := piJ_spec a A m0 d j0 hA hd hJ B
  have := uact_k a A B k
  rw [lmul_comm, ← hk] at this
  exact iso_Wu_of a _ _ _ _ this

/-- Theorem thm:typeIII (B): for `B, B' ∈ ℂ[t^{±1}]_J` and `Ã = A(γt)`, the map `exp(ad kη)σ_{1,0,γ,μ}`
is an isomorphism `W_{(A,B)} → W_{(Ã,B')}` iff `k = 0` and `B' = μB(γt)`. -/
theorem typeIII_B (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B B' : ℤ →₀ ℂ) (hB : InJ j0 d B) (hB' : InJ j0 d B') (k : ℤ →₀ ℂ)
    (γ μ : ℂ) (hγ : γ ≠ 0) :
    (∀ x y, Ek a k (sig 1 0 γ μ (Wu A B x y)) = Wu (phiE 1 γ A) B' (Ek a k (sig 1 0 γ μ x)) (Ek a k (sig 1 0 γ μ y))) ↔
      (k = 0 ∧ B' = μ • phiE 1 γ B) := by
  have e := iso_A_L a k 1 0 γ μ (Or.inl rfl) hγ A B (phiE 1 γ A) B'
  simp only [Wu, Int.cast_one, one_smul, shiftL_zero, true_and] at e ⊢
  rw [e]
  constructor
  · intro h
    have hk : k = 0 := by
      apply window_unique a (phiE 1 γ A) m0 d j0 (hasWin_phi A m0 d hA γ hγ) hd hJ k
      have : DL a (lmul k (phiE 1 γ A)) = μ • phiE 1 γ B - B' := by rw [lmul_comm, h]; abel
      rw [this]; exact inJ_sub (inJ_phi hB γ μ) hB'
    subst hk
    exact ⟨rfl, by rw [h, lmul_zero_right, map_zero, sub_zero]⟩
  · rintro ⟨rfl, h⟩; rw [h, lmul_zero_right, map_zero, sub_zero]

/-- Theorem thm:typeIII (C): for `B, B' ∈ ℂ[t^{±1}]_J`, `W_{(A,B)} ≅ W_{(A,B')}` iff either
`B' = μB(γt)` with `γ ∈ H_A^+`, or `2a ∈ ℤ` and `B' = π_J(μt^{-2a}B(γt^{-1}))` with `γ ∈ H_A^-`. -/
theorem typeIII_C (a : ℂ) (AD : AutDescr a) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d)
    (hd : 1 ≤ d) (hJ : Admissible a j0 d) (B B' : ℤ →₀ ℂ) (hB : InJ j0 d B) (hB' : InJ j0 d B') :
    IsoP a (-1) (Wu A B) (Wu A B') ↔
      (∃ γ μ : ℂ, γ ≠ 0 ∧ μ ≠ 0 ∧ phiE 1 γ A = A ∧ B' = μ • phiE 1 γ B) ∨
      (∃ s : ℤ, (s:ℂ) = -2 * a ∧ ∃ γ μ : ℂ, γ ≠ 0 ∧ μ ≠ 0 ∧ ((-1:ℤ):ℂ) • phiE (-1) γ A = A ∧
        B' = piJ a A j0 d (shiftL s (μ • phiE (-1) γ B))) := by
  rw [iso_Wu_iff a AD]
  constructor
  · rintro ⟨k, ε, s, γ, μ, hε, hγ, hμ, hs, hA', hB'e⟩
    rcases admP_cases a ε s hε hs with ⟨rfl, rfl⟩ | ⟨rfl, hs'⟩
    · rw [Int.cast_one, one_smul] at hA'
      rw [shiftL_zero] at hB'e
      have hk : k = 0 := by
        apply window_unique a A m0 d j0 hA hd hJ k
        have : DL a (lmul k A) = μ • phiE 1 γ B - B' := by
          rw [lmul_comm, hB'e]; abel
        rw [this]; exact inJ_sub (inJ_phi hB γ μ) hB'
      subst hk
      refine Or.inl ⟨γ, μ, hγ, hμ, hA'.symm, ?_⟩
      rw [hB'e, lmul_zero_right, map_zero, sub_zero]
    · refine Or.inr ⟨s, hs', γ, μ, hγ, hμ, hA'.symm, ?_⟩
      symm
      refine piJ_unique a A m0 d j0 hA hd hJ _ B' k hB' ?_
      rw [hB'e, lmul_comm]
  · rintro (⟨γ, μ, hγ, hμ, hA', rfl⟩ | ⟨s, hs, γ, μ, hγ, hμ, hA', rfl⟩)
    · refine ⟨0, 1, 0, γ, μ, Or.inl rfl, hγ, hμ, by simp, by rw [Int.cast_one, one_smul, hA'], ?_⟩
      rw [shiftL_zero, lmul_zero_right, map_zero, sub_zero]
    · obtain ⟨-, k, hk⟩ := piJ_spec a A m0 d j0 hA hd hJ (shiftL s (μ • phiE (-1) γ B))
      refine ⟨k, -1, s, γ, μ, Or.inr rfl, hγ, hμ, by rw [hs]; push_cast; ring, hA'.symm, ?_⟩
      rw [hk, lmul_comm]

/-- Theorem thm:typeIII, the zero class: `W_{(A,0)} ≅ W_{(A,B')}` with `B' ∈ ℂ[t^{±1}]_J` iff `B' = 0`. -/
theorem typeIII_zero (a : ℂ) (AD : AutDescr a) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d)
    (hd : 1 ≤ d) (hJ : Admissible a j0 d) (B' : ℤ →₀ ℂ) (hB' : InJ j0 d B') :
    IsoP a (-1) (Wu A 0) (Wu A B') ↔ B' = 0 := by
  rw [typeIII_C a AD A m0 d j0 hA hd hJ 0 B' (fun j hj => by simp at hj) hB']
  constructor
  · rintro (⟨γ, μ, -, -, -, rfl⟩ | ⟨s, -, γ, μ, -, -, -, rfl⟩)
    · simp
    · rw [map_zero, smul_zero, show shiftL s 0 = 0 by simp [shiftL]]
      exact piJ_of_inJ a A m0 d j0 hA hd hJ 0 (fun j hj => by simp at hj)
  · rintro rfl; exact Or.inl ⟨1, 1, one_ne_zero, one_ne_zero, phiE_one A, by simp⟩

/-- Theorem thm:typeIII, "the group `G_A` is finite modulo the scalars": `H_A^+` is finite. -/
theorem HA_plus_finite (A : ℤ →₀ ℂ) (hA : TwoPt A) : Set.Finite {γ : ℂ | γ ≠ 0 ∧ phiE 1 γ A = A} := by
  set g := A.support.gcd id
  have hg : g ≠ 0 := by
    intro h0
    rw [Finset.gcd_eq_zero_iff] at h0
    obtain ⟨i, j, hij, hi, hj⟩ := hA
    have := h0 i (Finsupp.mem_support_iff.2 hi); have := h0 j (Finsupp.mem_support_iff.2 hj)
    simp only [id] at *; omega
  have hg0 : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  apply Set.Finite.subset (Polynomial.nthRootsFinset g.natAbs (1:ℂ)).finite_toSet
  rintro γ ⟨hγ, h⟩
  rw [lem_HA_plus A γ hγ] at h
  rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by omega) 1]
  have h' : γ ^ ((g.natAbs : ℕ) : ℤ) = 1 := by rw [show ((g.natAbs : ℕ) : ℤ) = g by omega]; exact h
  rw [zpow_natCast] at h'; exact h'

/-- `H_A^-` is finite (it is empty or a coset of `H_A^+`, Lemma lem:HA). -/
theorem HA_minus_finite (A : ℤ →₀ ℂ) (hA : TwoPt A) :
    Set.Finite {γ : ℂ | γ ≠ 0 ∧ ((-1:ℤ):ℂ) • phiE (-1) γ A = A} := by
  by_cases hne : ∃ γ0, γ0 ≠ 0 ∧ ((-1:ℤ):ℂ) • phiE (-1) γ0 A = A
  · obtain ⟨γ0, hγ0, h0⟩ := hne
    apply ((HA_plus_finite A hA).image (fun x => γ0 * x)).subset
    rintro γ ⟨hγ, h⟩
    exact ⟨γ / γ0, ⟨div_ne_zero hγ hγ0, lem_HA_coset A γ γ0 hγ hγ0 h h0⟩, by field_simp⟩
  · exact Set.Finite.subset Set.finite_empty (fun γ hγ => hne ⟨γ, hγ.1, hγ.2⟩)

/-- the relation of Theorem thm:typeIII (C) on `ℂ[t^{±1}]_J` is an equivalence relation (the orbit
relation of the group `G_A`). -/
theorem typeIII_equiv (a : ℂ) (AD : AutDescr a) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d)
    (hd : 1 ≤ d) (hJ : Admissible a j0 d) :
    Equivalence (fun B B' : {B : ℤ →₀ ℂ // InJ j0 d B} => IsoP a (-1) (Wu A B.1) (Wu A B'.1)) :=
  ⟨fun B => isoP_refl _ _ _, fun h => isoP_symm h, fun h h' => isoP_trans h h'⟩

/-! ### Proposition prop:flip -/

/-- Proposition prop:flip, preamble: if `H_A^- ≠ ∅`, then `supp A ⊂ [-d/2, d/2]`, i.e. `m0 = -d/2`. -/
theorem flip_symm (A : ℤ →₀ ℂ) (m0 d : ℤ) (hA : HasWin A m0 d) (γ : ℂ)
    (h : ((-1:ℤ):ℂ) • phiE (-1) γ A = A) : d = -2 * m0 := by
  rw [lem_HA_minus] at h
  obtain ⟨h1, h2, h3⟩ := hA
  have r : ∀ j, A j ≠ 0 → A (-j) ≠ 0 := by
    intro j hj h0; apply hj; rw [h j, h0, mul_zero, neg_zero]
  have u1 := h3 _ (r _ h1)
  have u2 := h3 _ (r _ h2)
  omega

/-- Proposition prop:flip (A): `a ∈ 1/2 + ℤ` (`s = -2a` odd) and `J = {j : |j + a| ≤ (d-1)/2}`, i.e.
`2j₀ + d - 1 = s`. Then `j ↦ s - j` preserves `J`, `J` is admissible, and
`π_J(μt^{-2a}B(γt^{-1})) = Σ_{j∈J} μγ^{-2a-j}β_{-2a-j}t^j`. -/
theorem flip_A (a : ℂ) (s : ℤ) (hs : (s:ℂ) = -2 * a) (hodd : ∃ h : ℤ, s = 2 * h + 1)
    (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d) (hJ0 : 2 * j0 + d - 1 = s)
    (γ μ : ℂ) (B : ℤ →₀ ℂ) (hB : InJ j0 d B) :
    (∀ j, (j0 ≤ j ∧ j ≤ j0 + d - 1) ↔ (j0 ≤ s - j ∧ s - j ≤ j0 + d - 1)) ∧
    Admissible a j0 d ∧
    piJ a A j0 d (shiftL s (μ • phiE (-1) γ B)) = shiftL s (μ • phiE (-1) γ B) ∧
    ∀ N, shiftL s (μ • phiE (-1) γ B) N = μ * γ ^ (s - N) * B (s - N) := by
  obtain ⟨h, rfl⟩ := hodd
  have hadm : Admissible a j0 d := by
    intro n hn
    exfalso
    have : (2 * n : ℤ) = 2 * h + 1 := by
      exact_mod_cast (show ((2 * n : ℤ) : ℂ) = ((2 * h + 1 : ℤ) : ℂ) by
        rw [hs]; push_cast; linear_combination 2 * hn)
    omega
  have coef : ∀ N, shiftL (2 * h + 1) (μ • phiE (-1) γ B) N = μ * γ ^ (2 * h + 1 - N) * B (2 * h + 1 - N) :=
    fun N => by rw [act_apply (-1) _ (Or.inr rfl), show -1 * (N - (2 * h + 1)) = 2 * h + 1 - N by ring]
  have hX : InJ j0 d (shiftL (2 * h + 1) (μ • phiE (-1) γ B)) := by
    intro j hj
    rw [coef] at hj
    have := hB _ (fun h0 => hj (by rw [h0, mul_zero]))
    omega
  exact ⟨fun j => by omega, hadm, piJ_of_inJ a A m0 d j0 hA hd hadm _ hX, coef⟩

/-- the polynomial `R = (2/(dα_{-d/2})) Σ_{-d/2 < i ≤ d/2} iα_i t^{i-a}` of Proposition prop:flip (B),
written as `(eα_{-e})^{-1}D_a(t^{-a}A) + t^{-a-e}` with `e = d/2`, `n₀ = -a`. -/
noncomputable def flipR (a : ℂ) (n0 e : ℤ) (A : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  (((e:ℂ) * A (-e))⁻¹) • DL a (lmul (single n0 1) A) + single (n0 - e) 1

/-- Proposition prop:flip (B): `a = -n₀ ∈ ℤ`, `supp A ⊂ [-e, e]`, `d = 2e`, `J = {n₀-e+1, …, n₀+e}`.
Then `R` has the coefficients `(2/(dα_{-e}))(N-n₀)α_{N-n₀}` for `n₀-e < N ≤ n₀+e` (and `0` otherwise),
`R ∈ ℂ[t^{±1}]_J`, and `t^{n₀-e} ≡ R` modulo `D_a(Aℂ[t^{±1}])`. -/
theorem flip_B (a : ℂ) (n0 : ℤ) (hn0 : (n0:ℂ) + a = 0) (A : ℤ →₀ ℂ) (e : ℤ) (he : 1 ≤ e)
    (hA : HasWin A (-e) (2 * e)) :
    (∀ N, flipR a n0 e A N = if n0 - e < N ∧ N ≤ n0 + e then
        2 / (((2 * e : ℤ) : ℂ) * A (-e)) * ((N - n0 : ℤ) : ℂ) * A (N - n0) else 0) ∧
    InJ (n0 - e + 1) (2 * e) (flipR a n0 e A) ∧
    single (n0 - e) 1 = flipR a n0 e A - DL a (lmul A ((((e:ℂ) * A (-e))⁻¹) • single n0 1)) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  have he0 : (e:ℂ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have coef : ∀ N, flipR a n0 e A N = ((e:ℂ) * A (-e))⁻¹ * (((N - n0 : ℤ) : ℂ) * A (N - n0)) +
      (if n0 - e = N then 1 else 0) := by
    intro N
    have h1 : ((N:ℂ) + a) = ((N - n0 : ℤ) : ℂ) := by push_cast; linear_combination hn0
    rw [flipR, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, DL_apply, lmul_single_left, one_mul,
      single_apply, h1]
  have zA : ∀ M, (M < -e ∨ -e + 2 * e < M) → A M = 0 := by
    intro M hM; by_contra h'; have := hA3 M h'; omega
  have formula : ∀ N, flipR a n0 e A N = if n0 - e < N ∧ N ≤ n0 + e then
      2 / (((2 * e : ℤ) : ℂ) * A (-e)) * ((N - n0 : ℤ) : ℂ) * A (N - n0) else 0 := by
    intro N
    rw [coef]
    by_cases h1 : N = n0 - e
    · subst h1
      rw [if_pos rfl, if_neg (by omega), show n0 - e - n0 = -e by ring]
      push_cast; field_simp; ring
    · rw [if_neg (Ne.symm h1)]
      split_ifs with h2
      · push_cast; field_simp; ring
      · rw [zA (N - n0) (by omega)]; ring
  refine ⟨formula, fun N hN => ?_, ?_⟩
  · rw [formula] at hN
    split_ifs at hN with h2
    · omega
    · exact absurd rfl hN
  · rw [lmul_comm, lmul_smul_left, map_smul]
    ext N
    simp only [flipR, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply]
    ring

/-- Proposition prop:flip (B), "hence": for `B ∈ ℂ[t^{±1}]_J`, `π_J(μt^{-2a}B(γt^{-1}))` is obtained
from `X = μt^{-2a}B(γt^{-1})` by replacing its monomial at `t^{-a-d/2}` by the same multiple of `R`. -/
theorem flip_B_proj (a : ℂ) (n0 : ℤ) (hn0 : (n0:ℂ) + a = 0) (A : ℤ →₀ ℂ) (e : ℤ) (he : 1 ≤ e)
    (hA : HasWin A (-e) (2 * e)) (γ μ : ℂ) (B : ℤ →₀ ℂ) (hB : InJ (n0 - e + 1) (2 * e) B)
    (X : ℤ →₀ ℂ) (hXd : X = shiftL (2 * n0) (μ • phiE (-1) γ B)) :
    piJ a A (n0 - e + 1) (2 * e) X = X - single (n0 - e) (X (n0 - e)) + X (n0 - e) • flipR a n0 e A := by
  obtain ⟨-, hR, hcong⟩ := flip_B a n0 hn0 A e he hA
  have hJ : Admissible a (n0 - e + 1) (2 * e) := by
    intro n hn
    have : n = n0 := by exact_mod_cast (show (n:ℂ) = n0 by linear_combination hn - hn0)
    omega
  have hX : ∀ N, X N = μ * γ ^ (2 * n0 - N) * B (2 * n0 - N) := fun N => by
    rw [hXd, act_apply (-1) _ (Or.inr rfl), show -1 * (N - 2 * n0) = 2 * n0 - N by ring]
  have hXJ : InJ (n0 - e + 1) (2 * e) (X - single (n0 - e) (X (n0 - e))) := by
    intro N hN
    by_cases h1 : N = n0 - e
    · subst h1; simp at hN
    · rw [Finsupp.sub_apply, single_apply, if_neg (Ne.symm h1), sub_zero, hX] at hN
      have := hB _ (fun h0 => hN (by rw [h0, mul_zero]))
      omega
  refine piJ_unique a A (-e) (2 * e) (n0 - e + 1) hA (by omega) hJ X _
    ((-X (n0 - e)) • ((((e:ℂ) * A (-e))⁻¹) • single n0 1)) (inJ_add hXJ (inJ_smul hR _)) ?_
  rw [lmul_comm, lmul_smul_right, map_smul]
  have : DL a (lmul A ((((e:ℂ) * A (-e))⁻¹) • single n0 1)) = flipR a n0 e A - single (n0 - e) 1 := by
    rw [hcong]; abel
  rw [this, neg_smul, sub_neg_eq_add, smul_sub, smul_single_one]
  abel

end Wab
