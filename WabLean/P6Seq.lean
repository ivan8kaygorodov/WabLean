/-
  PART 6: the three recursions of Lemma lem:localinner-b, step (3) (`b = 0, 1, 2`):
  if a sequence agrees on every admissible triple `(n, n+r, n+2r)` (`r ≥ 1`, `n ≤ 0 ≤ n+2r`) with
  some `α + βm`, resp. `αm + βm²`, resp. `αm + βm³`, then it is globally of this form.
-/
import WabLean.P6LocB1

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false
set_option linter.unusedVariables false

namespace Wab

/-- `u` agrees with `α f₁ + β f₂` on every admissible triple -/
def FitsTriples (f1 f2 : ℤ → ℂ) (u : ℤ → ℂ) : Prop :=
  ∀ n r : ℤ, 1 ≤ r → n ≤ 0 → 0 ≤ n + 2 * r → ∃ α β : ℂ,
    u n = α * f1 n + β * f2 n ∧ u (n + r) = α * f1 (n + r) + β * f2 (n + r) ∧
    u (n + 2 * r) = α * f1 (n + 2 * r) + β * f2 (n + 2 * r)

lemma fits_sub (f1 f2 u : ℤ → ℂ) (h : FitsTriples f1 f2 u) (α0 β0 : ℂ) :
    FitsTriples f1 f2 (fun m => u m - (α0 * f1 m + β0 * f2 m)) := by
  intro n r hr hn hn2
  obtain ⟨α, β, h1, h2, h3⟩ := h n r hr hn hn2
  exact ⟨α - α0, β - β0, by simp only [h1]; ring, by simp only [h2]; ring, by simp only [h3]; ring⟩

/-! ### `b = 0`: `α + βm` -/

theorem seq0 (u : ℤ → ℂ) (h : FitsTriples (fun _ => 1) (fun m => (m:ℂ)) u) :
    ∃ α β : ℂ, ∀ m, u m = α * 1 + β * m := by
  set w : ℤ → ℂ := fun m => u m - (u 0 * 1 + (u 1 - u 0) * m)
  have hw := fits_sub _ _ u h (u 0) (u 1 - u 0)
  -- arithmetic progressions
  have ap : ∀ n r : ℤ, 1 ≤ r → n ≤ 0 → 0 ≤ n + 2 * r → w n + w (n + 2 * r) = 2 * w (n + r) := by
    intro n r hr hn hn2
    obtain ⟨α, β, h1, h2, h3⟩ := hw n r hr hn hn2
    simp only at h1 h2 h3; simp only [w]; rw [h1, h2, h3]; push_cast; ring
  have w0 : w 0 = 0 := by simp [w]
  have w1 : w 1 = 0 := by simp [w]
  have neg : ∀ r : ℤ, 1 ≤ r → w (-r) = - w r := by
    intro r hr; have := ap (-r) r hr (by omega) (by omega)
    rw [show -r + 2 * r = r by ring, show -r + r = 0 by ring, w0] at this
    linear_combination this
  have step : ∀ r : ℤ, 1 ≤ r → w (r + 1) = w (r - 1) := by
    intro r hr
    have := ap (1 - r) r hr (by omega) (by omega)
    rw [show 1 - r + 2 * r = r + 1 by ring, show 1 - r + r = 1 by ring, w1] at this
    by_cases hr1 : r = 1
    · subst hr1; simp at this ⊢; rw [w0] at this ⊢; linear_combination this
    · have := neg (r - 1) (by omega)
      rw [show -(r - 1) = 1 - r by ring] at this
      linear_combination ‹w (1 - r) + w (r + 1) = 2 * 0› - this
  have pos : ∀ m : ℕ, w m = 0 ∧ w (m + 1) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using w0, by simpa using w1⟩
    | succ k ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have := step ((k:ℤ) + 1) (by omega)
      push_cast; rw [show (k:ℤ) + 1 + 1 = (k:ℤ) + 1 + 1 by ring, this, show (k:ℤ) + 1 - 1 = k by ring]
      exact ih.1
  have all : ∀ m : ℤ, w m = 0 := by
    intro m
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm; exact (pos k).1
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have := neg (-m) (by omega); rw [neg_neg] at this
      rw [this, hk, (pos k).1, neg_zero]
  exact ⟨u 0, u 1 - u 0, fun m => by have := all m; simp only [w] at this; linear_combination this⟩

/-! ### `b = 1`: `αm + βm²` -/

theorem seq1 (u : ℤ → ℂ) (h : FitsTriples (fun m => (m:ℂ)) (fun m => (m:ℂ) ^ 2) u) :
    ∃ α β : ℂ, ∀ m, u m = α * m + β * (m:ℂ) ^ 2 := by
  set β0 : ℂ := (u 2 - 2 * u 1) / 2
  set α0 : ℂ := u 1 - β0
  set w : ℤ → ℂ := fun m => u m - (α0 * m + β0 * (m:ℂ) ^ 2)
  have hw := fits_sub _ _ u h α0 β0
  have w1 : w 1 = 0 := by simp [w, α0]
  have w2 : w 2 = 0 := by simp only [w, α0, β0]; push_cast; ring
  have w0 : w 0 = 0 := by
    obtain ⟨α, β, -, h2, -⟩ := hw (-1) 1 le_rfl (by norm_num) (by norm_num)
    simp only at h2; rw [show (-1:ℤ) + 1 = 0 by ring] at h2; simp only [w]; rw [h2]; simp
  -- the relation `x(x+r) w(x-r) + x(x-r) w(x+r) = 2(x-r)(x+r) w(x)` on admissible triples
  have rel : ∀ n r : ℤ, 1 ≤ r → n ≤ 0 → 0 ≤ n + 2 * r →
      ((n + r : ℤ) : ℂ) * ((n + 2 * r : ℤ) : ℂ) * w n + ((n + r : ℤ) : ℂ) * (n : ℂ) * w (n + 2 * r) =
        2 * (n : ℂ) * ((n + 2 * r : ℤ) : ℂ) * w (n + r) := by
    intro n r hr hn hn2
    obtain ⟨α, β, h1, h2, h3⟩ := hw n r hr hn hn2
    simp only at h1 h2 h3; simp only [w]; rw [h1, h2, h3]; push_cast; ring
  set v : ℤ → ℂ := fun m => w m / m
  have wv : ∀ m : ℤ, w m = m * v m := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [w0]
    · have : (m:ℂ) ≠ 0 := by exact_mod_cast hm
      simp only [v]; field_simp
  -- arithmetic progressions for `v` on triples avoiding `0`
  have apv : ∀ n r : ℤ, 1 ≤ r → n < 0 → 0 < n + 2 * r → n + r ≠ 0 →
      v n + v (n + 2 * r) = 2 * v (n + r) := by
    intro n r hr hn hn2 hnr
    have e := rel n r hr hn.le hn2.le
    rw [wv n, wv (n + r), wv (n + 2 * r)] at e
    have h1 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne
    have h2 : ((n + r : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hnr
    have h3 : ((n + 2 * r : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hn2.ne'
    have : ((n:ℂ) * ((n + r : ℤ) : ℂ) * ((n + 2 * r : ℤ) : ℂ)) * (v n + v (n + 2 * r) - 2 * v (n + r)) = 0 := by
      linear_combination e
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero h1 h2) h3)
    linear_combination this
  have v1 : v 1 = 0 := by simp [v, w1]
  have v2 : v 2 = 0 := by simp [v, w2]
  -- `v(-s) + v(s+2) = 0` and `v(-s) + v(2q+s) = 2v(q)`
  have A : ∀ s : ℤ, 1 ≤ s → v (-s) + v (s + 2) = 0 := by
    intro s hs
    have := apv (-s) (s + 1) (by omega) (by omega) (by omega) (by omega)
    rw [show -s + 2 * (s + 1) = s + 2 by ring, show -s + (s + 1) = 1 by ring, v1] at this
    linear_combination this
  have B : ∀ q s : ℤ, 1 ≤ q → 1 ≤ s → v (-s) + v (2 * q + s) = 2 * v q := by
    intro q s hq hs
    have := apv (-s) (q + s) (by omega) (by omega) (by omega) (by omega)
    rw [show -s + 2 * (q + s) = 2 * q + s by ring, show -s + (q + s) = q by ring] at this
    exact this
  have C : ∀ k : ℤ, 3 ≤ k → v (k + 2) = v k := by
    intro k hk
    have h1 := A (k - 2) (by omega); have h2 := B 2 (k - 2) (by norm_num) (by omega)
    rw [show k - 2 + 2 = k by ring] at h1
    rw [show 2 * 2 + (k - 2) = k + 2 by ring, v2] at h2
    linear_combination h2 - h1
  have D : ∀ s : ℤ, 1 ≤ s → ∀ t : ℕ, v (s + 2 + 2 * t) = v (s + 2) := by
    intro s hs t
    induction t with
    | zero => simp
    | succ t ih =>
      have := C (s + 2 + 2 * t) (by omega)
      push_cast; rw [show s + 2 + 2 * ((t:ℤ) + 1) = s + 2 + 2 * t + 2 by ring, this, ih]
  have vpos : ∀ q : ℤ, 1 ≤ q → v q = 0 := by
    intro q hq
    have hB := B q 1 hq le_rfl; have hA := A 1 le_rfl
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q - 1 by omega)
    have hD := D 1 le_rfl t
    rw [show (1:ℤ) + 2 + 2 * t = 2 * q + 1 by omega] at hD
    have : 2 * v q = 0 := by rw [← hB, hD]; linear_combination hA
    linear_combination this / 2
  have vall : ∀ m : ℤ, m ≠ 0 → v m = 0 := by
    intro m hm
    rcases lt_or_gt_of_ne hm with h' | h'
    · have := A (-m) (by omega); rw [neg_neg, vpos (-m + 2) (by omega)] at this; linear_combination this
    · exact vpos m h'
  refine ⟨α0, β0, fun m => ?_⟩
  by_cases hm : m = 0
  · subst hm; have := w0; simp only [w] at this; simp; linear_combination this
  · have := wv m; rw [vall m hm, mul_zero] at this; simp only [w] at this; linear_combination this

/-! ### `b = 2`: `αm + βm³` -/

theorem seq2 (u : ℤ → ℂ) (h : FitsTriples (fun m => (m:ℂ)) (fun m => (m:ℂ) ^ 3) u) :
    ∃ α β : ℂ, ∀ m, u m = α * m + β * (m:ℂ) ^ 3 := by
  set β0 : ℂ := (u 2 - 2 * u 1) / 6
  set α0 : ℂ := u 1 - β0
  set w : ℤ → ℂ := fun m => u m - (α0 * m + β0 * (m:ℂ) ^ 3)
  have hw := fits_sub _ _ u h α0 β0
  have w1 : w 1 = 0 := by simp [w, α0]
  have w2 : w 2 = 0 := by simp only [w, α0, β0]; push_cast; ring
  -- `w` is odd and `w 0 = 0`
  have odd : ∀ r : ℤ, 1 ≤ r → w (-r) = - w r ∧ w 0 = 0 := by
    intro r hr
    obtain ⟨α, β, h1, h2, h3⟩ := hw (-r) r hr (by omega) (by omega)
    simp only at h1 h2 h3
    rw [show -r + r = 0 by ring] at h2; rw [show -r + 2 * r = r by ring] at h3
    exact ⟨by simp only [w]; rw [h1, h3]; push_cast; ring, by simp only [w]; rw [h2]; simp⟩
  have w0 : w 0 = 0 := (odd 1 le_rfl).2
  -- two zeros with different squares force the third value on the triple to vanish
  have three : ∀ n r : ℤ, 1 ≤ r → n ≤ 0 → 0 ≤ n + 2 * r → ∀ x1 x2 x3 : ℤ,
      x1 ∈ ({n, n + r, n + 2 * r} : Finset ℤ) → x2 ∈ ({n, n + r, n + 2 * r} : Finset ℤ) →
      x3 ∈ ({n, n + r, n + 2 * r} : Finset ℤ) → x1 ≠ 0 → x2 ≠ 0 → x1 ^ 2 ≠ x2 ^ 2 →
      w x1 = 0 → w x2 = 0 → w x3 = 0 := by
    intro n r hr hn hn2 x1 x2 x3 h1 h2 h3 hx1 hx2 hsq e1 e2
    obtain ⟨α, β, f1, f2, f3⟩ := hw n r hr hn hn2
    simp only at f1 f2 f3
    have fit : ∀ x ∈ ({n, n + r, n + 2 * r} : Finset ℤ), w x = α * x + β * (x:ℂ) ^ 3 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp only [w]; exact f1
      · simp only [w]; exact f2
      · simp only [w]; exact f3
    have g1 := fit x1 h1; have g2 := fit x2 h2; have g3 := fit x3 h3
    rw [e1] at g1; rw [e2] at g2
    have hx1' : (x1:ℂ) ≠ 0 := by exact_mod_cast hx1
    have hx2' : (x2:ℂ) ≠ 0 := by exact_mod_cast hx2
    have k1 : α + β * (x1:ℂ) ^ 2 = 0 := by
      have : (x1:ℂ) * (α + β * (x1:ℂ) ^ 2) = 0 := by linear_combination -g1
      exact (mul_eq_zero.1 this).resolve_left hx1'
    have k2 : α + β * (x2:ℂ) ^ 2 = 0 := by
      have : (x2:ℂ) * (α + β * (x2:ℂ) ^ 2) = 0 := by linear_combination -g2
      exact (mul_eq_zero.1 this).resolve_left hx2'
    have hsq' : (x1:ℂ) ^ 2 - (x2:ℂ) ^ 2 ≠ 0 := by
      intro h0; apply hsq; exact_mod_cast (show ((x1 ^ 2 : ℤ) : ℂ) = ((x2 ^ 2 : ℤ) : ℂ) by push_cast; linear_combination h0)
    have hβ : β = 0 := by
      have : β * ((x1:ℂ) ^ 2 - (x2:ℂ) ^ 2) = 0 := by linear_combination k1 - k2
      exact (mul_eq_zero.1 this).resolve_right hsq'
    have hα : α = 0 := by rw [hβ] at k1; simpa using k1
    rw [g3, hα, hβ]; ring
  have wm1 : w (-1) = 0 := by rw [(odd 1 le_rfl).1, w1, neg_zero]
  have wm2 : w (-2) = 0 := by rw [(odd 2 (by norm_num)).1, w2, neg_zero]
  have w5 : w 5 = 0 :=
    three (-1) 3 (by norm_num) (by norm_num) (by norm_num) (-1) 2 5 (by simp) (by simp) (by simp)
      (by norm_num) (by norm_num) (by norm_num) wm1 w2
  have w3 : w 3 = 0 := by
    have : w (-3) = 0 :=
      three (-3) 4 (by norm_num) (by norm_num) (by norm_num) 1 5 (-3) (by simp) (by simp) (by simp)
        (by norm_num) (by norm_num) (by norm_num) w1 w5
    rw [(odd 3 (by norm_num)).1] at this; linear_combination -this
  have wpos : ∀ q : ℕ, w ((q:ℤ) + 1) = 0 ∧ w ((q:ℤ) + 2) = 0 := by
    intro q
    induction q with
    | zero => exact ⟨by simpa using w1, by simpa using w2⟩
    | succ q ih =>
      refine ⟨by push_cast; rw [show (q:ℤ) + 1 + 1 = q + 2 by ring]; exact ih.2, ?_⟩
      -- `w(q+3) = 0` from the triple `(2 - (q+3), 1, q+3)`
      push_cast
      set Q : ℤ := (q:ℤ) + 3
      rw [show (q:ℤ) + 1 + 2 = Q by ring]
      by_cases hq : q = 0
      · subst hq; simpa [Q] using w3
      · have hneg : w (2 - Q) = 0 := by
          rw [show 2 - Q = -((q:ℤ) + 1) by ring, (odd ((q:ℤ) + 1) (by omega)).1, ih.1, neg_zero]
        exact three (2 - Q) (Q - 1) (by omega) (by omega) (by omega) 1 (2 - Q) Q
          (by simp [Q]) (by simp) (by simp [Q]; right; right; ring)
          (by norm_num) (by omega) (by
            intro h0
            have : ((2 - Q) ^ 2 : ℤ) = 1 := h0.symm
            have hQ4 : 4 ≤ Q := by simp only [Q]; omega
            nlinarith) w1 hneg
  have wall : ∀ m : ℤ, w m = 0 := by
    intro m
    rcases lt_trichotomy m 0 with hm | hm | hm
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
      have := (odd (-m) (by omega)).1; rw [neg_neg] at this
      rw [this, show -m = (k:ℤ) + 1 by omega, (wpos k).1, neg_zero]
    · subst hm; exact w0
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 1 by omega)
      rw [show m = (k:ℤ) + 1 by omega]; exact (wpos k).1
  exact ⟨α0, β0, fun m => by have := wall m; simp only [w] at this; linear_combination this⟩

end Wab
