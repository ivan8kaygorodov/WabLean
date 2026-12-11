/-
  PART 8: Lemma lem:basic (B) and (C): the derived algebra and the center of `W(a,b)`.
-/
import WabLean.P7TwoLoc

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

/-- the derived algebra `[W,W]` (span of all brackets) -/
noncomputable def derived (a b : ℂ) : Submodule ℂ W := Submodule.span ℂ {z | ∃ x y, z = br a b x y}

lemma br_mem_derived (a b : ℂ) (x y : W) : br a b x y ∈ derived a b :=
  Submodule.subset_span ⟨x, y, rfl⟩

lemma L_mem_derived (a b : ℂ) (k : ℤ) : L k ∈ derived a b := by
  by_cases hk : k = 0
  · subst hk
    have h : br a b (L 1) (L (-1)) = (2:ℂ) • L 0 := by
      simp [L, brB]; rw [← Finsupp.single_add]; norm_num
    have : L 0 = (1/2 : ℂ) • br a b (L 1) (L (-1)) := by rw [h, smul_smul]; norm_num
    rw [this]; exact Submodule.smul_mem _ _ (br_mem_derived a b _ _)
  · have h : br a b (L k) (L 0) = (k:ℂ) • L k := by simp [L, brB]
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    have : L k = (1/(k:ℂ)) • br a b (L k) (L 0) := by rw [h, smul_smul, one_div, inv_mul_cancel₀ hk', one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (br_mem_derived a b _ _)

lemma I_mem_derived (a b : ℂ) (m : ℤ) (hm : (m:ℂ) + a ≠ 0) : I m ∈ derived a b := by
  have h : br a b (L 0) (I m) = (-((m:ℂ) + a)) • I m := by simp [L, I, brB]
  have hm' : -((m:ℂ) + a) ≠ 0 := neg_ne_zero.2 hm
  have : I m = (1/(-((m:ℂ) + a))) • br a b (L 0) (I m) := by
    rw [h, smul_smul, one_div, inv_mul_cancel₀ hm', one_smul]
  rw [this]; exact Submodule.smul_mem _ _ (br_mem_derived a b _ _)

lemma I_mem_derived' (a b : ℂ) (hb : b ≠ 1) (m : ℤ) : I m ∈ derived a b := by
  by_cases hm : (m:ℂ) + a = 0
  · have h : br a b (L 1) (I (m - 1)) = (1 - b) • I m := by
      have e : (1 - b) = -(((m - 1 : ℤ):ℂ) + a + b * ((1:ℤ):ℂ)) := by
        push_cast; linear_combination hm
      rw [e]; simp [L, I, brB]
    have hb' : (1 - b) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
    have : I m = (1/(1 - b)) • br a b (L 1) (I (m - 1)) := by
      rw [h, smul_smul, one_div, inv_mul_cancel₀ hb', one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (br_mem_derived a b _ _)
  · exact I_mem_derived a b m hm

lemma single_eq_smul (i : Idx) (c : ℂ) : single i c = c • single i (1:ℂ) := by simp

/-- Lemma lem:basic (B), first part: `W(a,b)` is perfect unless `b = 1` and `a ∈ ℤ`. -/
theorem basic_B_perfect (a b : ℂ) (h : ¬ (b = 1 ∧ ∃ A : ℤ, a = A)) : derived a b = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [← x.sum_single]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [single_eq_smul]; refine Submodule.smul_mem _ _ ?_
  obtain ⟨_|_, n⟩ := i
  · exact L_mem_derived a b n
  · by_cases hb : b = 1
    · apply I_mem_derived a b n
      intro hn; exact h ⟨hb, -n, by push_cast; linear_combination hn⟩
    · exact I_mem_derived' a b hb n

/-- Lemma lem:basic (B), second part: for `b = 1`, `a = A ∈ ℤ`, `[W,W] = ker ε_a`. -/
theorem basic_B_kernel (A : ℤ) (x : W) : x ∈ derived (A:ℂ) 1 ↔ epsA A x = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun z _ => epsA A z = 0) ?_ ?_ ?_ ?_ hx
    · rintro z ⟨y, y', rfl⟩; exact epsA_br A y y'
    · simp [epsA]
    · intro u v _ _ hu hv; rw [epsA_add, hu, hv, add_zero]
    · intro c u _ hu; rw [epsA_smul, hu, mul_zero]
  · intro hx
    rw [← x.sum_single]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    rw [single_eq_smul]; refine Submodule.smul_mem _ _ ?_
    obtain ⟨_|_, n⟩ := i
    · exact L_mem_derived _ _ n
    · apply I_mem_derived
      intro hn
      have hn' : n = -A := by
        have : ((n + A : ℤ) : ℂ) = 0 := by push_cast; exact hn
        have := Int.cast_eq_zero.1 this; omega
      subst hn'
      exact (Finsupp.mem_support_iff.1 hi) hx

/-- coefficients of `[L_0, z]` -/
lemma brL0_false (a b : ℂ) (z : W) (n : ℤ) : (br a b (L 0) z) (false, n) = -(n:ℂ) * z (false, n) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single i c =>
    obtain ⟨_|_, m⟩ := i <;> simp [L, brB, single_apply] <;> split_ifs <;> simp_all <;> ring

lemma brL0_true (a b : ℂ) (z : W) (m : ℤ) : (br a b (L 0) z) (true, m) = -((m:ℂ) + a) * z (true, m) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single i c =>
    obtain ⟨_|_, n⟩ := i <;> simp [L, brB, single_apply] <;> split_ifs <;> simp_all <;> ring

/-- Lemma lem:basic (C): the center of `W(a,b)` is `ℂ I_{-a}` if `b = 0` and `a ∈ ℤ`, and zero otherwise. -/
theorem basic_C (a b : ℂ) (z : W) :
    (∀ y, br a b z y = 0) ↔ (z = 0 ∨ ∃ A : ℤ, a = A ∧ b = 0 ∧ ∃ c : ℂ, z = c • I (-A)) := by
  constructor
  · intro hz
    have h0 : br a b (L 0) z = 0 := by rw [br_antisymm, hz, neg_zero]
    have hL : ∀ n, n ≠ 0 → z (false, n) = 0 := by
      intro n hn
      have := brL0_false a b z n; rw [h0] at this
      have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
      have : -(n:ℂ) * z (false, n) = 0 := by simpa using this.symm
      exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hn')
    have hI : ∀ m : ℤ, (m:ℂ) + a ≠ 0 → z (true, m) = 0 := by
      intro m hm
      have := brL0_true a b z m; rw [h0] at this
      have : -((m:ℂ) + a) * z (true, m) = 0 := by simpa using this.symm
      exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hm)
    by_cases hint : ∃ A : ℤ, a = A
    · obtain ⟨A, rfl⟩ := hint
      have hz' : z = z (false, 0) • L 0 + z (true, -A) • I (-A) := by
        ext ⟨t, n⟩
        rcases t with _ | _
        · by_cases hn : n = 0
          · subst hn; simp [I, L]
          · simp [I, L, hL n hn, single_apply, Ne.symm hn]
        · by_cases hn : n = -A
          · subst hn; simp [I, L]
          · rw [hI n (by
              intro h; apply hn
              have : ((n + A : ℤ) : ℂ) = 0 := by push_cast; exact h
              have := Int.cast_eq_zero.1 this; omega)]
            simp [I, L, single_apply, Ne.symm hn]
      have h2 := hz (L 1)
      rw [hz'] at h2
      have e2 : br (A:ℂ) b (z (false, 0) • L 0 + z (true, -A) • I (-A)) (L 1) =
          (-z (false, 0)) • L 1 + (z (true, -A) * b) • I (1 - A) := by
        simp [I, L, brB]; ring_nf
      rw [e2] at h2
      have hx0 : z (false, 0) = 0 := by
        have := congrArg (fun v : W => v (false, 1)) h2; simpa [I, L] using this
      have hyb : z (true, -A) * b = 0 := by
        have := congrArg (fun v : W => v (true, 1 - A)) h2; simpa [I, L] using this
      rw [hx0, zero_smul, zero_add] at hz'
      by_cases hb : b = 0
      · exact Or.inr ⟨A, rfl, hb, _, hz'⟩
      · left
        have hy : z (true, -A) = 0 := (mul_eq_zero.1 hyb).resolve_right hb
        rw [hz', hy, zero_smul]
    · left
      push Not at hint
      have hI' : ∀ m : ℤ, z (true, m) = 0 := fun m => hI m (fun h => hint (-m) (by push_cast; linear_combination h))
      have hz' : z = z (false, 0) • L 0 := by
        ext ⟨t, n⟩
        rcases t with _ | _
        · by_cases hn : n = 0
          · subst hn; simp [L]
          · simp [L, hL n hn, single_apply, Ne.symm hn]
        · simp [L, hI' n]
      have h2 := hz (L 1)
      rw [hz'] at h2
      have e2 : br a b (z (false, 0) • L 0) (L 1) = (-z (false, 0)) • L 1 := by simp [L, brB]
      rw [e2] at h2
      have hx0 : z (false, 0) = 0 := by
        have := congrArg (fun v : W => v (false, 1)) h2; simpa [L] using this
      rw [hz', hx0, zero_smul]
  · rintro (rfl | ⟨A, rfl, rfl, c, rfl⟩) y
    · simp
    · rw [map_smul, LinearMap.smul_apply, central_I, smul_zero]

end Wab
