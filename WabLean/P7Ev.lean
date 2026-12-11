/-
  PART 7: evaluation of Laurent polynomials and their `D_0`-derivatives at a point,
  `e_j(f) = (D_0^j f)(z) = Σ_N f_N N^j z^N`; the Leibniz rule, a Vandermonde lemma, and the
  order argument behind Lemma lem:kernels(C) ("a simple root forces `b ∈ ℤ_{≤0}`").
-/
import WabLean.P6AutG
import Mathlib.Analysis.Complex.Polynomial.Basic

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

/-- `e_j(f) = (D_0^j f)(z) = Σ_N f_N N^j z^N`. -/
noncomputable def evL (z : ℂ) (j : ℕ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun N : ℤ => (N:ℂ) ^ j * z ^ N)

lemma evL_single (z : ℂ) (j : ℕ) (N : ℤ) (c : ℂ) : evL z j (single N c) = c * ((N:ℂ) ^ j * z ^ N) := by
  simp [evL, linearCombination_single, smul_eq_mul]

lemma evL_DL (z : ℂ) (j : ℕ) (c : ℂ) (f : ℤ →₀ ℂ) : evL z j (DL c f) = evL z (j+1) f + c * evL z j f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; ring
  | single N x => rw [DL_single, evL_single, evL_single, evL_single]; ring

lemma evL_lmul_single (z : ℂ) (hz : z ≠ 0) (j : ℕ) (i l : ℤ) (c d : ℂ) :
    evL z j (lmul (single i c) (single l d)) =
      ∑ m ∈ Finset.range (j+1), (j.choose m : ℂ) * evL z m (single i c) * evL z (j - m) (single l d) := by
  rw [lmul_single_single, evL_single]
  simp only [evL_single]
  push_cast
  rw [add_pow, zpow_add₀ hz]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _; ring

/-- the Leibniz rule for `e_j`. -/
theorem evL_lmul (z : ℂ) (hz : z ≠ 0) (j : ℕ) (f g : ℤ →₀ ℂ) :
    evL z j (lmul f g) = ∑ m ∈ Finset.range (j+1), (j.choose m : ℂ) * evL z m f * evL z (j - m) g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [lmul_zero_left]
  | add f f' hf hf' =>
    rw [lmul_add_left, map_add, hf, hf', ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; rw [map_add]; ring
  | single i c =>
    induction g using Finsupp.induction_linear with
    | zero => simp [lmul_zero_right]
    | add g g' hg hg' =>
      rw [lmul_add_right, map_add, hg, hg', ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; rw [map_add]; ring
    | single l d => exact evL_lmul_single z hz j i l c d

lemma evL0_lmul (z : ℂ) (hz : z ≠ 0) (f g : ℤ →₀ ℂ) : evL z 0 (lmul f g) = evL z 0 f * evL z 0 g := by
  rw [evL_lmul z hz]; simp

/-- Vandermonde: if all `e_j(f)` vanish at `z ≠ 0`, then `f = 0`. -/
theorem evL_vanish (z : ℂ) (hz : z ≠ 0) (f : ℤ →₀ ℂ) (hf : ∀ j, evL z j f = 0) : f = 0 := by
  suffices H : ∀ n : ℕ, ∀ f : ℤ →₀ ℂ, f.support.card = n → (∀ j, evL z j f = 0) → f = 0 from H _ f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn hf
    by_contra hne
    obtain ⟨N0, hN0⟩ := Finsupp.support_nonempty_iff.2 hne
    set g := DL (-(N0:ℂ)) f with hg
    have hgj : ∀ j, evL z j g = 0 := fun j => by rw [hg, evL_DL, hf, hf]; ring
    have hsub : g.support ⊆ f.support.erase N0 := by
      intro N hN
      rw [Finsupp.mem_support_iff, hg, DL_apply] at hN
      rw [Finset.mem_erase, Finsupp.mem_support_iff]
      refine ⟨fun h => hN (by rw [h]; ring), fun h => hN (by rw [h, mul_zero])⟩
    have hcard : g.support.card < n := by
      rw [← hn]; exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hN0)
    have g0 := ih _ hcard g rfl hgj
    have hf1 : ∀ N, N ≠ N0 → f N = 0 := by
      intro N hN
      have := congrArg (fun y : ℤ →₀ ℂ => y N) g0
      simp only [hg, DL_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (Int.cast_injective (α := ℂ) (by linear_combination h)) hN
      · exact h
    have hfs : f = single N0 (f N0) := by
      ext N; by_cases h : N = N0
      · subst h; simp
      · rw [single_apply, if_neg (Ne.symm h), hf1 N h]
    have h0 := hf 0
    rw [hfs, evL_single] at h0
    simp only [pow_zero, one_mul] at h0
    have : f N0 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h (zpow_ne_zero _ hz)
    exact (Finsupp.mem_support_iff.1 hN0) this

/-- `M(P)k = PD_a(k) + bD_0(P)k`. -/
lemma MB_eq (a b : ℂ) (P k : ℤ →₀ ℂ) : MB a b P k = lmul P (DL a k) + b • lmul (DL 0 P) k := by
  induction P using Finsupp.induction_linear with
  | zero => simp [lmul_zero_left]
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply, hf, hg, lmul_add_left, map_add, lmul_add_left, smul_add]; abel
  | single n x =>
    induction k using Finsupp.induction_linear with
    | zero => simp [lmul_zero_right]
    | add f g hf hg => rw [map_add, hf, hg, map_add, lmul_add_right, lmul_add_right, smul_add]; abel
    | single j y =>
      rw [show single n x = x • single n (1:ℂ) by simp, show single j y = y • single j (1:ℂ) by simp]
      simp only [map_smul, LinearMap.smul_apply, MB_single_single, lmul_smul_left, lmul_smul_right,
        DL_single, lmul_single_single]
      ext N
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, single_apply]
      split_ifs <;> ring

/-- the order argument of Lemma lem:kernels(C): if `R(z) = 0`, `(D_0R)(z) ≠ 0` (a simple root
`z ≠ 0`) and `M(R)k = 0` with `k ≠ 0`, then `b = -r` for some `r ∈ ℕ`. -/
theorem ker_root_order (a b z : ℂ) (hz : z ≠ 0) (R k : ℤ →₀ ℂ) (hR0 : evL z 0 R = 0) (hR1 : evL z 1 R ≠ 0)
    (hk : k ≠ 0) (hM : MB a b R k = 0) : ∃ r : ℕ, b = -(r:ℂ) := by
  classical
  have hex : ∃ j, evL z j k ≠ 0 := by
    by_contra h; push Not at h; exact hk (evL_vanish z hz k h)
  obtain ⟨r, hr, hlt⟩ : ∃ r, evL z r k ≠ 0 ∧ ∀ i < r, evL z i k = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by
      have := Nat.find_min hex hi; push Not at this; exact this⟩
  have E := congrArg (evL z r) hM
  rw [MB_eq, map_add, map_smul, evL_lmul z hz, evL_lmul z hz, map_zero, smul_eq_mul] at E
  have S2 : ∑ m ∈ Finset.range (r+1), (r.choose m : ℂ) * evL z m (DL 0 R) * evL z (r - m) k
      = evL z 1 R * evL z r k := by
    rw [Finset.sum_eq_single 0]
    · simp [evL_DL]
    · intro m hm hm0
      rw [hlt (r - m) (by have := Finset.mem_range.1 hm; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos r)) h
  have S1 : ∑ m ∈ Finset.range (r+1), (r.choose m : ℂ) * evL z m R * evL z (r - m) (DL a k)
      = (r:ℂ) * evL z 1 R * evL z r k := by
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0; simp [hR0]
    · rw [Finset.sum_eq_single 1]
      · rw [evL_DL, show r - 1 + 1 = r by omega, hlt (r-1) (by omega)]; simp
      · intro m hm hm1
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; rw [hR0]; ring
        · have hm' := Finset.mem_range.1 hm
          rw [evL_DL, hlt (r - m + 1) (by omega), hlt (r - m) (by omega)]; ring
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [S1, S2] at E
  refine ⟨r, ?_⟩
  have : ((r:ℂ) + b) * (evL z 1 R * evL z r k) = 0 := by linear_combination E
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h (mul_ne_zero hR1 hr)

/-! ### The roots `ζ, ζ²` of `1 + t + t²` -/

lemma exists_zeta : ∃ ζ : ℂ, ζ ^ 2 + ζ + 1 = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 : ℂ)
  exact ⟨(-1 + s) / 2, by linear_combination (1/4 : ℂ) * hs.symm⟩

section zeta
variable {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0)
include hζ

lemma zeta_ne_zero : ζ ≠ 0 := by rintro rfl; norm_num at hζ
lemma zeta_cube : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
lemma zeta_sq_root : (ζ ^ 2) ^ 2 + ζ ^ 2 + 1 = 0 := by linear_combination (ζ ^ 2 - ζ + 1) * hζ
lemma zeta_ne_sq : ζ - ζ ^ 2 ≠ 0 := by
  intro h0
  have h1 : 2 * ζ + 1 = 0 := by linear_combination hζ + h0
  have h2 : ζ = -1/2 := by linear_combination h1 / 2
  rw [h2] at h0; norm_num at h0
lemma zeta_two : 1 + 2 * ζ ≠ 0 := by
  intro h1
  have h2 : ζ = -1/2 := by linear_combination h1 / 2
  rw [h2] at hζ; norm_num at hζ
end zeta

/-- `P_e = t^e(1 + t + t²)` -/
noncomputable def Pe (e : ℤ) : ℤ →₀ ℂ := single e 1 + single (e+1) 1 + single (e+2) 1

lemma evL0_Pe (z : ℂ) (hz : z ≠ 0) (e : ℤ) : evL z 0 (Pe e) = z ^ e * (1 + z + z ^ 2) := by
  simp only [Pe, map_add, evL_single, pow_zero, one_mul, zpow_add₀ hz]; simp; ring

lemma evL1_Pe (z : ℂ) (hz : z ≠ 0) (e : ℤ) :
    evL z 1 (Pe e) = z ^ e * ((e:ℂ) * (1 + z + z ^ 2) + z + 2 * z ^ 2) := by
  simp only [Pe, map_add, evL_single, pow_one, one_mul, zpow_add₀ hz]; push_cast; simp; ring

lemma Pe_root (hζ : ζ ^ 2 + ζ + 1 = 0) (e : ℤ) : evL ζ 0 (Pe e) = 0 := by
  rw [evL0_Pe ζ (zeta_ne_zero hζ), show 1 + ζ + ζ ^ 2 = 0 by linear_combination hζ, mul_zero]

lemma Pe_simple (hζ : ζ ^ 2 + ζ + 1 = 0) (e : ℤ) : evL ζ 1 (Pe e) ≠ 0 := by
  have hz := zeta_ne_zero hζ
  rw [evL1_Pe ζ hz, show (e:ℂ) * (1 + ζ + ζ ^ 2) + ζ + 2 * ζ ^ 2 = ζ * (1 + 2 * ζ) by linear_combination (e:ℂ) * hζ]
  exact mul_ne_zero (zpow_ne_zero _ hz) (mul_ne_zero hz (zeta_two hζ))

end Wab
