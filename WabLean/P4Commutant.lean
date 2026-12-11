/-
  PART 4: Lemma lem:commutant for `L = W(a,-1)`:
  if `ad u ∘ H - H ∘ ad u = R_{v_u}` for every `u`, then `H = R_{H(L_0)}`.
-/
import WabLean.P2Der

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

/-! ### Coefficients of brackets and products -/

lemma cL_false (a : ℂ) (n : ℤ) (y : W) (N : ℤ) :
    (br a (-1) (L n) y) (false, N) = ((n:ℂ) - ((N - n : ℤ) : ℂ)) * y (false, N - n) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single j d =>
    obtain ⟨_|_, m⟩ := j <;> simp [L, brB, single_apply] <;> split_ifs <;>
      first | (exfalso; omega) | (subst_vars; push_cast; ring1) | simp_all | ring1

lemma cL_true (a : ℂ) (n : ℤ) (y : W) (N : ℤ) :
    (br a (-1) (L n) y) (true, N) = -(((N - n : ℤ) : ℂ) + a - n) * y (true, N - n) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single j d =>
    obtain ⟨_|_, m⟩ := j <;> simp [L, brB, single_apply] <;> split_ifs <;>
      first | (exfalso; omega) | (subst_vars; push_cast; ring1) | simp_all | ring1

lemma cI_true (a : ℂ) (k : ℤ) (y : W) (N : ℤ) :
    (br a (-1) (I k) y) (true, N) = ((k:ℂ) + a - ((N - k : ℤ) : ℂ)) * y (false, N - k) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single j d =>
    obtain ⟨_|_, m⟩ := j <;> simp [I, brB, single_apply] <;> split_ifs <;>
      first | (exfalso; omega) | (subst_vars; push_cast; ring1) | simp_all | ring1

lemma cst_L (z : W) (m : ℤ) (t : Bool) (N : ℤ) : (st z (L m)) (t, N) = z (t, N - m) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]
  | single j d =>
    obtain ⟨_|_, n⟩ := j <;> rcases t <;> simp [L, stB, single_apply] <;> split_ifs <;>
      first | (exfalso; omega) | rfl | simp_all

lemma cst_I_true (z : W) (m : ℤ) (N : ℤ) : (st z (I m)) (true, N) = z (false, N - m) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg]
  | single j d =>
    obtain ⟨_|_, n⟩ := j <;> simp [I, stB, single_apply] <;> split_ifs <;>
      first | (exfalso; omega) | rfl | simp_all

lemma br_L_L0 (a : ℂ) (n : ℤ) : br a (-1) (L n) (L 0) = (n:ℂ) • L n := by simp [L, brB]
lemma br_I_L0 (a : ℂ) (k : ℤ) : br a (-1) (I k) (L 0) = ((k:ℂ) + a) • I k := by simp [I, L, brB]
lemma br_L_Lm (a : ℂ) (n m : ℤ) : br a (-1) (L n) (L m) = ((n:ℂ) - m) • L (n + m) := by simp [L, brB]
lemma br_L_Im (a : ℂ) (n m : ℤ) : br a (-1) (L n) (I m) = (-((m:ℂ) + a - n)) • I (n + m) := by
  simp only [L, I, br_single, brB, mul_one, one_mul, smul_single, smul_eq_mul]; congr 1; ring
lemma br_I_Lm (a : ℂ) (k m : ℤ) : br a (-1) (I k) (L m) = ((k:ℂ) + a - m) • I (k + m) := by
  simp only [L, I, br_single, brB, mul_one, one_mul, smul_single, smul_eq_mul]; congr 1; ring
lemma br_I_Im (a : ℂ) (k m : ℤ) : br a (-1) (I k) (I m) = 0 := by simp [I, brB]

/-- normalization of the coefficient equations in the proof of Lemma lem:commutant -/
macro "csimp" " at " h:ident : tactic => `(tactic| (simp only [br_L_L0, br_I_L0, br_L_Lm, br_L_Im,
    br_I_Lm, br_I_Im, map_smul, map_zero, map_neg, LinearMap.smul_apply, LinearMap.zero_apply,
    LinearMap.neg_apply, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply, Int.cast_zero, Int.cast_one, zero_smul, smul_zero, sub_self, cL_false, cL_true,
    cI_true, cst_L, cst_I_true, neg_zero, sub_zero, zero_sub, zero_mul, mul_zero,
    add_sub_cancel_left, add_sub_cancel_right, zero_add, add_zero] at $h:ident; try push_cast at $h:ident))

/-! ### Lemma lem:commutant -/

/-- Lemma lem:commutant (`L = W(a,-1)`): a linear map `H` such that every commutator
`ad u ∘ H - H ∘ ad u` is a multiplication operator `R_v` is itself `R_h` with `h = H(L_0)`. -/
theorem lem_commutant (a : ℂ) (H : W →ₗ[ℂ] W)
    (hH : ∀ u, ∃ v, ∀ x, br a (-1) u (H x) - H (br a (-1) u x) = st v x) :
    ∀ x, H x = st (H (L 0)) x := by
  set h := H (L 0)
  set K : W →ₗ[ℂ] W := H - st h
  have hK0 : K (L 0) = 0 := by simp [K, h, st_comm _ (L 0), st_one]
  -- `K` satisfies the hypothesis as well
  have hK : ∀ u, ∃ v, ∀ x, br a (-1) u (K x) - K (br a (-1) u x) = st v x := by
    intro u
    obtain ⟨v, hv⟩ := hH u
    refine ⟨v - (br a (-1) u h - st h (br a (-1) u (L 0))), fun x => ?_⟩
    have := lem_Rw_3 a u h x
    simp only [K, LinearMap.sub_apply, map_sub, LinearMap.sub_apply] at this ⊢
    rw [← this, ← hv x]; abel
  -- equation (eq:commutant)
  have E : ∀ u x, br a (-1) u (K x) - K (br a (-1) u x) = - st (K (br a (-1) u (L 0))) x := by
    intro u x
    obtain ⟨v, hv⟩ := hK u
    have h0 := hv (L 0)
    rw [hK0, map_zero, zero_sub, st_comm, st_one] at h0
    rw [hv x, ← h0, map_neg, LinearMap.neg_apply]
  have Ec : ∀ u x (t : Bool) (N : ℤ), (br a (-1) u (K x)) (t, N) - (K (br a (-1) u x)) (t, N) =
      - (st (K (br a (-1) u (L 0))) x) (t, N) := by
    intro u x t N; have := congrArg (fun z : W => z (t, N)) (E u x); simpa using this
  -- Step (1): `K` commutes with `ad L_0`
  have S1L : ∀ (m N : ℤ), ((m:ℂ) - N) * (K (L m)) (false, N) = 0 ∧
      ((m:ℂ) - N - a) * (K (L m)) (true, N) = 0 := by
    intro m N
    have e1 := Ec (L 0) (L m) false N
    have e2 := Ec (L 0) (L m) true N
    csimp at e1; csimp at e2
    constructor
    · linear_combination e1
    · linear_combination e2
  have S1I : ∀ (m N : ℤ), ((m:ℂ) + a - N) * (K (I m)) (false, N) = 0 ∧
      ((m:ℂ) - N) * (K (I m)) (true, N) = 0 := by
    intro m N
    have e1 := Ec (L 0) (I m) false N
    have e2 := Ec (L 0) (I m) true N
    csimp at e1; csimp at e2
    constructor
    · linear_combination e1
    · linear_combination e2
  -- Step (2): `K(L_m) = 0`
  have kap : ∀ (n : ℤ), (K (L n)) (false, n) = 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; rw [hK0]; rfl
    have e := Ec (L n) (L n) false (n + n)
    csimp at e
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have : (n:ℂ) * (K (L n)) (false, n) = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left hn'
  have KLf : ∀ (m N : ℤ), (K (L m)) (false, N) = 0 := by
    intro m N
    by_cases hN : N = m
    · subst hN; exact kap N
    · have := (S1L m N).1
      have hmN : (m:ℂ) - N ≠ 0 := by
        intro h0; apply hN; exact_mod_cast (show (N:ℂ) = m by linear_combination -h0)
      exact (mul_eq_zero.1 this).resolve_left hmN
  have KLt : ∀ (n j : ℤ), (K (L n)) (true, j) = 0 := by
    intro n j
    by_cases hn : n = 0
    · subst hn; rw [hK0]; rfl
    have e := Ec (L n) (L n) true (j + n)
    csimp at e
    have f := (S1L n j).2
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have : (n:ℂ) * (K (L n)) (true, j) = 0 := by linear_combination e - f
    exact (mul_eq_zero.1 this).resolve_left hn'
  have KL : ∀ (m : ℤ), K (L m) = 0 := by
    intro m; ext ⟨t, N⟩; rcases t with _ | _
    · exact KLf m N
    · exact KLt m N
  -- Steps (3), (4): `K(I_m) = 0`
  have rho : ∀ (m : ℤ), (K (I m)) (true, m) = 0 := by
    intro m
    have e3 := Ec (L 1) (I m) true (1 + m)
    have e4 := Ec (I m) (L 1) true (m + 1)
    csimp at e3; csimp at e4
    simp only [KL, map_zero, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply, neg_zero,
      sub_zero, zero_sub, add_comm (1:ℤ) m] at e3 e4
    linear_combination e3 + e4
  have KIt : ∀ (m N : ℤ), (K (I m)) (true, N) = 0 := by
    intro m N
    by_cases hN : N = m
    · subst hN; exact rho N
    · have := (S1I m N).2
      have hmN : (m:ℂ) - N ≠ 0 := by
        intro h0; apply hN; exact_mod_cast (show (N:ℂ) = m by linear_combination -h0)
      exact (mul_eq_zero.1 this).resolve_left hmN
  -- the Witt part of `K(I_m)`
  have tau1 : ∀ (m N : ℤ), (m:ℂ) + a ≠ 0 → (K (I m)) (false, N) = 0 := by
    intro m N hma
    by_cases hN : (N:ℂ) = m + a
    · have e := Ec (I m) (I m) true (m + N)
      csimp at e
      have : ((m:ℂ) + a) * (K (I m)) (false, N) = 0 := by
        linear_combination e + ((K (I m)) (false, N)) * hN
      exact (mul_eq_zero.1 this).resolve_left hma
    · have : ((m:ℂ) + a - N) ≠ 0 := by intro h0; apply hN; linear_combination -h0
      exact (mul_eq_zero.1 (S1I m N).1).resolve_left this
  have KIf : ∀ (m N : ℤ), (K (I m)) (false, N) = 0 := by
    intro m N
    by_cases hma : (m:ℂ) + a = 0
    · by_cases hN : (N:ℂ) = m + a
      · have e := Ec (I (m + 1)) (I m) true (m + 1 + N)
        csimp at e
        have hidx : m + 1 + N - m = N + 1 := by ring
        rw [hidx] at e
        have h1 : (K (I (m + 1))) (false, N + 1) = 0 := by
          apply tau1 (m + 1) (N + 1)
          push_cast; intro h0; exact one_ne_zero (by linear_combination h0 - hma : (1:ℂ) = 0)
        rw [h1] at e
        linear_combination e + ((K (I m)) (false, N)) * hN
      · have : ((m:ℂ) + a - N) ≠ 0 := by intro h0; apply hN; linear_combination -h0
        exact (mul_eq_zero.1 (S1I m N).1).resolve_left this
    · exact tau1 m N hma
  have KI : ∀ (m : ℤ), K (I m) = 0 := by
    intro m; ext ⟨t, N⟩; rcases t with _ | _
    · exact KIf m N
    · exact KIt m N
  -- conclusion
  have Kz : K = 0 := by
    apply Finsupp.lhom_ext; rintro ⟨_|_, n⟩ c
    · have : single (false, n) c = c • L n := by simp [L]
      rw [this, map_smul, KL, smul_zero]; rfl
    · have : single (true, n) c = c • I n := by simp [I]
      rw [this, map_smul, KI, smul_zero]; rfl
  intro x
  have := congrArg (fun F : W →ₗ[ℂ] W => F x) Kz
  simp only [K, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at this
  exact this

end Wab
