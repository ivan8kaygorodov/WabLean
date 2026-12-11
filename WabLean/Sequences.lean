/-
  Part 4 (Sequences): the recurrence lemmas of Section 5.
  * Lemma lem:recurrence (statement and proof as in the paper);
  * Lemma lem:monomial, via the bracket: `M_c(1+t^n)k` is the `I`-part of `[kη, L_0 + L_n]`
    in `W(c,-1)` (equation eq:bracketM);
  * Lemma lem:twopoint (A),(B), via the bracket `[kη, L_n + L_m]` in `W(a,b)`;
  * Lemma lem:crossing.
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

/-! ### Coefficients of `[kη, L_n]` -/

/-- `[kη, L_n] = M(t^n)k·η`, coefficientwise: `(M(t^n)k)_N = (N-n+a+bn) k_{N-n}`. -/
lemma br_eta_L_true (a b : ℂ) (k : ℤ →₀ ℂ) (n N : ℤ) :
    (br a b (eta k) (L n)) (true, N) = (((N - n : ℤ) : ℂ) + a + b * n) * k (N - n) := by
  induction k using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single i c =>
    simp only [eta_single, L, br_single, brB, mul_one]
    by_cases h : i = N - n
    · subst h; simp [single_apply]; ring
    · rw [Finsupp.smul_apply, single_apply, single_apply, if_neg, if_neg h]
      · simp
      · intro h2; simp only [Prod.mk.injEq, true_and] at h2; omega

lemma br_eta_L_false (a b : ℂ) (k : ℤ →₀ ℂ) (n N : ℤ) :
    (br a b (eta k) (L n)) (false, N) = 0 := by
  induction k using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]; ring
  | single i c => simp [L, brB, single_apply]

/-! ### Lemma lem:recurrence -/

theorem lem_recurrence (a : ℤ → ℂ) (hfin : {r | a r ≠ 0}.Finite) (θ e : ℂ) (he : e ≠ 0)
    (h : ∀ r : ℤ, (θ + r) * a r + (θ + r - 2) * a (r - 1) = if r = 0 then e else 0) :
    θ = 1 := by
  by_contra hθ
  set S := hfin.toFinset with hS
  have memS : ∀ r, r ∈ S ↔ a r ≠ 0 := by intro r; simp [S]
  -- the sequence is non-zero
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have z : ∀ r, a r = 0 := by
      intro r; by_contra hr; have := (memS r).2 hr; rw [hemp] at this; simp at this
    have := h 0; simp [z] at this; exact he this.symm
  set r0 := S.min' hne
  set r1 := S.max' hne
  have h0 : a r0 ≠ 0 := (memS r0).1 (S.min'_mem hne)
  have h1 : a r1 ≠ 0 := (memS r1).1 (S.max'_mem hne)
  have lo : ∀ r, r < r0 → a r = 0 := by
    intro r hr; by_contra hh; have := S.min'_le r ((memS r).2 hh); omega
  have hi : ∀ r, r1 < r → a r = 0 := by
    intro r hr; by_contra hh; have := S.le_max' r ((memS r).2 hh); omega
  have r01 : r0 ≤ r1 := S.min'_le r1 (S.max'_mem hne)
  have eqr1 := h (r1 + 1)
  rw [hi (r1+1) (by omega), show r1 + 1 - 1 = r1 by ring] at eqr1
  have eqr0 := h r0
  rw [lo (r0 - 1) (by omega)] at eqr0
  push_cast at eqr1 eqr0
  by_cases hr1 : r1 = -1
  · -- case r₁ = -1
    have hr0ne : r0 ≠ 0 := by omega
    rw [if_neg hr0ne] at eqr0
    have hθ0 : θ = -r0 := by
      have : θ + r0 = 0 := by
        rcases mul_eq_zero.1 (by linear_combination eqr0 : (θ + r0) * a r0 = 0) with h' | h'
        · exact h'
        · exact absurd h' h0
      linear_combination this
    have eq0 := h 0
    rw [hi 0 (by omega)] at eq0
    simp only [Int.cast_zero, add_zero, mul_zero, zero_add, if_true, zero_sub] at eq0
    -- eq0 : (θ - 2) * a (-1) = e
    have em1 : a (-1) ≠ 0 := by
      intro hz; rw [hz] at eq0; simp at eq0; exact he eq0.symm
    by_cases c1 : r0 = -1
    · apply hθ; rw [hθ0, c1]; push_cast; ring
    by_cases c2 : r0 = -2
    · rw [hθ0, c2] at eq0; push_cast at eq0; simp at eq0; exact he eq0.symm
    have r0le : r0 ≤ -3 := by omega
    -- a(r0+2) = 0, then propagate up to -1
    have step2 := h (r0 + 2)
    rw [if_neg (by omega)] at step2
    have q1 := h (r0 + 1)
    rw [if_neg (by omega)] at q1
    have a2 : a (r0 + 2) = 0 := by
      have e2 : (θ + ((r0 + 2 : ℤ) : ℂ) - 2) = 0 := by rw [hθ0]; push_cast; ring
      have e3 : (θ + ((r0 + 2 : ℤ) : ℂ)) = 2 := by rw [hθ0]; push_cast; ring
      rw [e2, e3] at step2; simpa using step2
    have prop : ∀ j : ℕ, r0 + 2 + j ≤ -1 → a (r0 + 2 + j) = 0 := by
      intro j
      induction j with
      | zero => intro _; simpa using a2
      | succ j ih =>
        intro hj
        have prev := ih (by omega)
        have eq := h (r0 + 2 + (j+1 : ℕ))
        rw [if_neg (by omega)] at eq
        have : r0 + 2 + ((j + 1 : ℕ) : ℤ) - 1 = r0 + 2 + j := by push_cast; ring
        rw [this, prev, mul_zero, add_zero] at eq
        have hc : θ + ((r0 + 2 + ((j+1 : ℕ) : ℤ) : ℤ) : ℂ) ≠ 0 := by
          rw [hθ0]; push_cast; intro hc
          have : ((j:ℂ) + 3) = 0 := by linear_combination hc
          have : ((j + 3 : ℕ) : ℂ) = 0 := by push_cast; exact this
          exact absurd (Nat.cast_eq_zero.1 this) (by omega)
        exact (mul_eq_zero.1 eq).resolve_left hc
    have := prop (Int.toNat (-r0 - 3)) (by omega)
    have e : r0 + 2 + ((Int.toNat (-r0 - 3) : ℕ) : ℤ) = -1 := by omega
    rw [e] at this; exact em1 this
  · -- case r₁ ≠ -1
    rw [if_neg (by omega)] at eqr1
    have hθ1 : θ = 1 - r1 := by
      have : θ + r1 + 1 - 2 = 0 := by
        rcases mul_eq_zero.1 (by linear_combination eqr1 : (θ + r1 + 1 - 2) * a r1 = 0) with h' | h'
        · exact h'
        · exact absurd h' h1
      linear_combination this
    have r1ne0 : r1 ≠ 0 := by intro hz; apply hθ; rw [hθ1, hz]; simp
    by_cases hr0 : r0 = 0
    · rw [if_pos hr0] at eqr0
      rw [hr0] at eqr0 h0; push_cast at eqr0
      -- eqr0 : (θ + 0) * a 0 = e
      have θne : θ ≠ 0 := by intro hz; rw [hz] at eqr0; simp at eqr0; exact he eqr0.symm
      have r1ne1 : r1 ≠ 1 := by intro hz; apply θne; rw [hθ1, hz]; simp
      have r1ge2 : 2 ≤ r1 := by omega
      -- forward propagation
      have prop : ∀ j : ℕ, (j : ℤ) ≤ r1 - 2 → a j ≠ 0 := by
        intro j
        induction j with
        | zero => intro _; simpa using h0
        | succ j ih =>
          intro hj
          have prev := ih (by omega)
          have eq := h ((j+1 : ℕ) : ℤ)
          rw [if_neg (by omega)] at eq
          have : ((j + 1 : ℕ) : ℤ) - 1 = j := by push_cast; ring
          rw [this] at eq
          intro hz; rw [hz, mul_zero, zero_add] at eq
          have hc : θ + (((j+1 : ℕ) : ℤ) : ℂ) - 2 ≠ 0 := by
            rw [hθ1]; push_cast; intro hc
            have : ((r1 : ℂ)) = (j:ℂ) := by linear_combination -hc
            have : r1 = (j:ℤ) := by exact_mod_cast this
            omega
          exact prev ((mul_eq_zero.1 eq).resolve_left hc)
      have nz := prop (Int.toNat (r1 - 2)) (by omega)
      have e : ((Int.toNat (r1 - 2) : ℕ) : ℤ) = r1 - 2 := by omega
      rw [e] at nz
      have eq := h (r1 - 1)
      rw [if_neg (by omega)] at eq
      have e1 : θ + ((r1 - 1 : ℤ) : ℂ) = 0 := by rw [hθ1]; push_cast; ring
      have e2 : θ + ((r1 - 1 : ℤ) : ℂ) - 2 = -2 := by rw [hθ1]; push_cast; ring
      have e3 : r1 - 1 - 1 = r1 - 2 := by ring
      rw [e2, e1, e3] at eq
      apply nz; simpa using eq
    · rw [if_neg hr0] at eqr0
      have hθ0 : θ = -r0 := by
        have : θ + r0 = 0 := by
          rcases mul_eq_zero.1 (by linear_combination eqr0 : (θ + r0) * a r0 = 0) with h' | h'
          · exact h'
          · exact absurd h' h0
        linear_combination this
      have hr : r0 = r1 - 1 := by
        have : (r0 : ℂ) = r1 - 1 := by linear_combination hθ0 - hθ1
        exact_mod_cast this
      have r1ne1 : r1 ≠ 1 := by omega
      have a0 : a 0 = 0 := by
        by_cases c : (0:ℤ) < r0
        · exact lo 0 c
        · exact hi 0 (by omega)
      have am1 : a (-1) = 0 := by
        by_cases c : (-1:ℤ) < r0
        · exact lo (-1) c
        · exact hi (-1) (by omega)
      have eq := h 0
      simp only [Int.cast_zero, add_zero, if_true, a0, mul_zero, zero_add, zero_sub, am1] at eq
      exact he eq.symm

/-! ### Lemma lem:monomial -/

/-- Lemma lem:monomial. Here `M_c(1+t^n)k` is the `I`-part of `[kη, L_0 + L_n]` in `W(c,-1)`
(eq:bracketM with `b = -1`, `a = c`). If its coefficients coincide with those of `e·t^j`
at all exponents `j + rn`, then `j + c = n`. -/
theorem lem_monomial (c : ℂ) (n j : ℤ) (hn : n ≠ 0) (e : ℂ) (he : e ≠ 0) (k : ℤ →₀ ℂ)
    (hk : ∀ r : ℤ, (br c (-1) (eta k) (L 0 + L n)) (true, j + r*n) = if r = 0 then e else 0) :
    (j:ℂ) + c = n := by
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  set al : ℤ → ℂ := fun r => k (j + r*n)
  have hfin : {r | al r ≠ 0}.Finite := by
    apply Set.Finite.subset (k.support.finite_toSet.preimage (f := fun r : ℤ => j + r*n)
      (by intro x _ y _ hxy; simp at hxy; rcases hxy with h | h <;> [exact h; exact absurd h hn]))
    intro r hr; simpa using hr
  have hrec := lem_recurrence al hfin ((j + c) / n) (e / n) (div_ne_zero he hnC) (by
    intro r
    have h := hk r
    simp only [map_add, Finsupp.add_apply, br_eta_L_true] at h
    have e1 : j + r * n - 0 = j + r * n := by ring
    have e2 : j + r * n - n = j + (r - 1) * n := by ring
    rw [e1, e2] at h
    simp only [al]
    split_ifs at h ⊢ with hr
    · subst hr; push_cast at h ⊢; field_simp; linear_combination h
    · push_cast at h ⊢; field_simp; linear_combination h)
  field_simp at hrec
  linear_combination hrec

/-! ### Lemma lem:twopoint -/

/-- The recurrence underlying Lemma lem:twopoint, for a finitely supported sequence. -/
theorem twopoint_seq (al : ℤ → ℂ) (hfin : {l | al l ≠ 0}.Finite) (c c' : ℤ → ℂ) (un um : ℂ)
    (h : ∀ l, c l * al l + c' (l-1) * al (l-1) =
      (if l = 0 then un else 0) + (if l = 1 then um else 0)) :
    (c 0 = 0 → (∀ l, l < 0 → c l ≠ 0) → un = 0) ∧
    ((∀ l, l ≠ 0 → l ≠ 1 → c l ≠ 0) → (∀ l, l ≠ 0 → c' l ≠ 0) → un * c' 0 = um * c 0) := by
  set S := hfin.toFinset
  have memS : ∀ l, l ∈ S ↔ al l ≠ 0 := by intro l; simp [S]
  by_cases hemp : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have z : ∀ l, al l = 0 := by
      intro l; by_contra hl; have := (memS l).2 hl; rw [hemp] at this; simp at this
    have h0 := h 0; have h1 := h 1; simp [z] at h0 h1
    exact ⟨fun _ _ => h0.symm, fun _ _ => by rw [← h0, ← h1]; ring⟩
  set l0 := S.min' hemp
  set l1 := S.max' hemp
  have a0 : al l0 ≠ 0 := (memS l0).1 (S.min'_mem hemp)
  have a1 : al l1 ≠ 0 := (memS l1).1 (S.max'_mem hemp)
  have lo : ∀ l, l < l0 → al l = 0 := by
    intro l hl; by_contra hh; have := S.min'_le l ((memS l).2 hh); omega
  have hi : ∀ l, l1 < l → al l = 0 := by
    intro l hl; by_contra hh; have := S.le_max' l ((memS l).2 hh); omega
  have l01 : l0 ≤ l1 := S.min'_le l1 (S.max'_mem hemp)
  refine ⟨fun hc0 hneg => ?_, fun hc hc' => ?_⟩
  · -- (A)
    by_cases hl0 : l0 < 0
    · have eq := h l0
      rw [lo (l0 - 1) (by omega), mul_zero, add_zero, if_neg (by omega), if_neg (by omega),
        add_zero] at eq
      exact absurd ((mul_eq_zero.1 eq).resolve_left (hneg l0 hl0)) a0
    · have eq := h 0
      simp only [zero_sub] at eq
      rw [lo (-1) (by omega), hc0] at eq; simp at eq; exact eq.symm
  · -- (B)
    have eqA := h (l1 + 1)
    rw [hi (l1+1) (by omega), mul_zero, zero_add, show l1 + 1 - 1 = l1 by ring] at eqA
    have eqB := h l0
    rw [lo (l0 - 1) (by omega), mul_zero, add_zero] at eqB
    have hl1 : l1 = -1 ∨ l1 = 0 := by
      by_contra hc2; push_neg at hc2
      rw [if_neg (by omega), if_neg (by omega), add_zero] at eqA
      exact a1 ((mul_eq_zero.1 eqA).resolve_left (hc' l1 hc2.2))
    have hl0 : l0 = 0 ∨ l0 = 1 := by
      by_contra hc2; push_neg at hc2
      rw [if_neg hc2.1, if_neg hc2.2, add_zero] at eqB
      exact a0 ((mul_eq_zero.1 eqB).resolve_left (hc l0 hc2.1 hc2.2))
    have hl00 : l0 = 0 := by omega
    have hl10 : l1 = 0 := by omega
    rw [hl10] at eqA; rw [hl00] at eqB
    simp at eqA eqB
    rw [← eqA, ← eqB]; ring

/-- Lemma lem:twopoint, stated with the bracket of `W(a,b)`:
if `[kη, L_n + L_m] = u_n I_{n+j} + u_m I_{m+j}` with `n < m`, `r = m-n`,
`c_l = j+a+bn+lr`, `c'_l = j+a+bm+lr`, then (A) and (B) hold. -/
theorem lem_twopoint (a b : ℂ) (j n m : ℤ) (hnm : n < m) (un um : ℂ) (k : ℤ →₀ ℂ)
    (hk : br a b (eta k) (L n + L m) = un • I (n+j) + um • I (m+j)) :
    let r := m - n
    let c : ℤ → ℂ := fun l => j + a + b*n + l*r
    let c' : ℤ → ℂ := fun l => j + a + b*m + l*r
    (c 0 = 0 → (∀ l, l < 0 → c l ≠ 0) → un = 0) ∧
    ((∀ l, l ≠ 0 → l ≠ 1 → c l ≠ 0) → (∀ l, l ≠ 0 → c' l ≠ 0) → un * c' 0 = um * c 0) := by
  intro r c c'
  have hr : 0 < r := by simp only [r]; omega
  set al : ℤ → ℂ := fun l => k (j + l*r)
  have hfin : {l | al l ≠ 0}.Finite := by
    apply Set.Finite.subset (k.support.finite_toSet.preimage (f := fun l : ℤ => j + l*r)
      (by intro x _ y _ hxy; simp at hxy; rcases hxy with h | h <;> [exact h; omega]))
    intro l hl; simpa using hl
  apply twopoint_seq al hfin c c' un um
  intro l
  have h := congrArg (fun z : W => z (true, n + j + l*r)) hk
  simp only [map_add, Finsupp.add_apply, br_eta_L_true, I, Finsupp.smul_apply,
    single_apply, Prod.mk.injEq, true_and, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  have e1 : n + j + l * r - n = j + l * r := by ring
  have e2 : n + j + l * r - m = j + (l - 1) * r := by simp only [r]; ring
  rw [e1, e2] at h
  simp only [al, c, c']
  have i1 : (n + j = n + j + l * r) ↔ l = 0 := by
    constructor
    · intro h'; have : l * r = 0 := by omega
      exact (mul_eq_zero.1 this).resolve_right (by omega)
    · intro h'; subst h'; ring
  have i2 : (m + j = n + j + l * r) ↔ l = 1 := by
    constructor
    · intro h'
      have : (l - 1) * r = 0 := by simp only [r] at h' ⊢; linarith
      have := (mul_eq_zero.1 this).resolve_right (by omega); omega
    · intro h'; subst h'; simp only [r]; ring
  simp only [i1, i2] at h
  rw [← h]
  push_cast; simp only [r]; push_cast; ring

/-! ### Lemma lem:crossing -/

/-- Lemma lem:crossing. `PD_0(g) + bD_0(P)g` is the `I`-part of `[gη, P]` in `W(0,b)`. -/
theorem lem_crossing (b : ℕ) (r n : ℤ) (hr : 1 ≤ r) (hn : n ≤ 0) (hn2 : 0 ≤ n + 2*r)
    (g : ℤ →₀ ℂ)
    (hg : ∀ N, N ≠ n → N ≠ n + r → N ≠ n + 2*r →
      (br 0 (b:ℂ) (eta g) (L n + L (n+r) + L (n+2*r))) (true, N) = 0) :
    ∀ i, i ≠ 0 → g i = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i0, hi0, hgi0⟩ := hcon
  have hne : g.support.Nonempty := ⟨i0, by simpa using hgi0⟩
  set g1 := g.support.max' hne
  set g0 := g.support.min' hne
  have hg1 : g g1 ≠ 0 := by simpa using g.support.max'_mem hne
  have hg0 : g g0 ≠ 0 := by simpa using g.support.min'_mem hne
  have hi : ∀ i, g1 < i → g i = 0 := by
    intro i hi; by_contra hh
    have := g.support.le_max' i (by simpa using hh); omega
  have lo : ∀ i, i < g0 → g i = 0 := by
    intro i hi; by_contra hh
    have := g.support.min'_le i (by simpa using hh); omega
  have hle : g0 ≤ i0 ∧ i0 ≤ g1 :=
    ⟨g.support.min'_le i0 (by simpa using hgi0), g.support.le_max' i0 (by simpa using hgi0)⟩
  rcases lt_or_gt_of_ne hi0 with hneg | hpos
  · -- g0 < 0: look at the coefficient of t^{n+g0}
    have hg0neg : g0 < 0 := by omega
    have h := hg (n + g0) (by omega) (by omega) (by omega)
    simp only [map_add, Finsupp.add_apply, br_eta_L_true] at h
    rw [lo (n + g0 - (n + r)) (by omega), lo (n + g0 - (n + 2*r)) (by omega)] at h
    rw [show n + g0 - n = g0 by ring] at h
    simp only [mul_zero, add_zero, zero_add] at h
    have hc : (((g0 : ℤ) : ℂ) + 0 + (b:ℂ) * n) ≠ 0 := by
      intro hz
      have : ((g0 + (b:ℤ) * n : ℤ) : ℂ) = 0 := by push_cast; linear_combination hz
      have := Int.cast_eq_zero.1 this
      have : (b:ℤ) * n ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
      omega
    exact hg0 ((mul_eq_zero.1 h).resolve_left (by intro hz; apply hc; push_cast at hz ⊢; linear_combination hz))
  · have hg1pos : 0 < g1 := by omega
    have h := hg (n + 2*r + g1) (by omega) (by omega) (by omega)
    simp only [map_add, Finsupp.add_apply, br_eta_L_true] at h
    rw [hi (n + 2*r + g1 - n) (by omega), hi (n + 2*r + g1 - (n + r)) (by omega)] at h
    rw [show n + 2*r + g1 - (n + 2*r) = g1 by ring] at h
    simp only [mul_zero, zero_add] at h
    have hc : (((g1 : ℤ) : ℂ) + 0 + (b:ℂ) * ((n + 2*r : ℤ) : ℂ)) ≠ 0 := by
      intro hz
      have : ((g1 + (b:ℤ) * (n + 2*r) : ℤ) : ℂ) = 0 := by push_cast at hz ⊢; linear_combination hz
      have := Int.cast_eq_zero.1 this
      have : 0 ≤ (b:ℤ) * (n + 2*r) := Int.mul_nonneg (by positivity) hn2
      omega
    exact hg1 ((mul_eq_zero.1 h).resolve_left (by intro hz; apply hc; push_cast at hz ⊢; linear_combination hz))

/-! ### Lemma lem:test-m (A) -/

/-- Lemma lem:test-m (A): if `t^{j₀} ∈ im M_a(P_i)`, `P_i = t^i(1+t)`, i.e.
`[kη, L_i + L_{i+1}] = I_{j₀}` in `W(a,-1)`, then `j₀ + a = 1 + 2i`. Hence for
`j₀ + a ∉ {1,3,5,7}` and `i ∈ {0,1,2,3}` no such `k` exists. -/
theorem lem_test_m_A (a : ℂ) (i j0 : ℤ) (k : ℤ →₀ ℂ)
    (hk : br a (-1) (eta k) (L i + L (i+1)) = I j0) : (j0:ℂ) + a = 1 + 2*i := by
  have hm := lem_monomial (a - i) 1 (j0 - i) one_ne_zero 1 one_ne_zero k (by
      intro r
      have h := congrArg (fun z : W => z (true, j0 + r)) hk
      simp only [map_add, Finsupp.add_apply, br_eta_L_true, I, single_apply, Prod.mk.injEq,
        true_and] at h
      simp only [map_add, Finsupp.add_apply, br_eta_L_true]
      have e1 : j0 - i + r * 1 - 0 = j0 + r - i := by ring
      have e2 : j0 - i + r * 1 - 1 = j0 + r - (i + 1) := by ring
      rw [e1, e2]
      by_cases hr : r = 0
      · subst hr; simp only [add_zero, if_true] at h ⊢; push_cast at h ⊢; linear_combination h
      · have hj : ¬ (j0 = j0 + r) := by omega
        rw [if_neg hj] at h; rw [if_neg hr]; push_cast at h ⊢; linear_combination h)
  push_cast at hm; linear_combination hm

end Wab
