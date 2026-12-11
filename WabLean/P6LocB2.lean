/-
  PART 6: Lemma lem:localinner-b, step (3): the exceptional case `a = A0 ∈ ℤ`, `b ∈ {0,1,2}`,
  `j = -a` (via Lemma lem:crossing and the recursions).
-/
import WabLean.P6Seq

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

/-- `O♭(P)_M = O♭(t^{M+a})_M · P_{M+a}` for `O ∈ 𝒪` -/
lemma IsO_coef (A0 : ℤ) (b : ℂ) (O : W →ₗ[ℂ] W) (hO : IsO (A0:ℂ) b O) (P : ℤ →₀ ℂ) (M : ℤ) :
    (O (witt P)) (true, M) = (O (L (M + A0))) (true, M) * P (M + A0) := by
  have hL : ∀ m, L m = witt (single m 1) := fun m => by simp [L]
  rcases hO with rfl | ⟨A1, ha, hb⟩
  · simp
  have hA : A1 = A0 := Int.cast_injective ha.symm
  subst hA
  rw [hL]
  rcases hb with ⟨-, α, β, rfl⟩ | ⟨-, β, rfl⟩ | ⟨-, β, rfl⟩ <;>
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Opow_coef, smul_eq_mul, single_eq_same, mul_one] <;> ring

/-- the exceptional triple: `u_m = g₀bm + O♭(t^m)_{m-a}` on every admissible triple -/
theorem triple_fit (A0 : ℤ) (b : ℂ) (bN : ℕ) (hbN : (bN:ℂ) = b) (u : ℤ → ℂ) (n r : ℤ) (hr : 1 ≤ r)
    (hn : n ≤ 0) (hn2 : 0 ≤ n + 2 * r)
    (hV : InV (A0:ℂ) b (single n 1 + single (n + r) 1 + single (n + 2 * r) 1)
      (single (n - A0) (u n) + single (n + r - A0) (u (n + r)) + single (n + 2 * r - A0) (u (n + 2 * r)))) :
    ∃ (g0 : ℂ) (O : W →ₗ[ℂ] W), IsO (A0:ℂ) b O ∧ ∀ m ∈ ({n, n + r, n + 2 * r} : Finset ℤ),
      u m = g0 * (b * m) + (O (L m)) (true, m - A0) := by
  obtain ⟨k, O, hO, hY⟩ := hV
  obtain ⟨-, -, -, hOs⟩ := IsO_props _ _ O hO
  set P := single n (1:ℂ) + single (n + r) 1 + single (n + 2 * r) 1
  set T : Finset ℤ := {n, n + r, n + 2 * r}
  have ew : witt P = L n + L (n + r) + L (n + 2 * r) := by simp [P, L]
  have hP : ∀ N, P N ≠ 0 → N ∈ T := by
    intro N hN; simp only [P, Finsupp.add_apply, single_apply] at hN
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    by_contra hc; push Not at hc
    rw [if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2.1), if_neg (Ne.symm hc.2.2)] at hN; simp at hN
  have hPT : ∀ m ∈ T, P m = 1 := by
    intro m hm; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [P, Finsupp.add_apply, single_apply]
    rcases hm with rfl | rfl | rfl <;> split_ifs <;> first | (exfalso; omega) | norm_num
  have hMB : ∀ (k : ℤ →₀ ℂ) M, MB (A0:ℂ) b P k M =
      ∑ p ∈ T, ((((M + A0 - p : ℤ)) : ℂ) + b * p) * k (M - p) := by
    intro k M
    rw [MB_apply, ew, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, br_eta_L_true,
      br_eta_L_true, br_eta_L_true]
    simp only [T]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    push_cast; ring
  -- restrict `k` to the class `-a` and shift
  set k' : ℤ →₀ ℂ := k.filter (fun i => r ∣ i + A0)
  set g : ℤ →₀ ℂ := shiftL A0 k'
  have hg : ∀ i, g i = k' (i - A0) := fun i => shiftL_apply A0 k' i
  have hcross := lem_crossing bN r n hr hn hn2 g (by
    intro N h1 h2 h3
    have hNT : N ∉ T := by simp only [T, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, br_eta_L_true, br_eta_L_true,
      br_eta_L_true, hg, hg, hg]
    by_cases hdiv : r ∣ N - n
    · have f : ∀ p ∈ T, k' (N - p - A0) = k (N - p - A0) := by
        intro p hp
        simp only [k', Finsupp.filter_apply]; rw [if_pos]
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
        rw [show N - p - A0 + A0 = N - p by ring]
        rcases hp with h | h | h <;> rw [h]
        · exact hdiv
        · rw [show N - (n + r) = N - n - r by ring]; exact dvd_sub hdiv dvd_rfl
        · rw [show N - (n + 2 * r) = N - n - r * 2 by ring]; exact dvd_sub hdiv (dvd_mul_right r 2)
      rw [f n (by simp [T]), f (n + r) (by simp [T]), f (n + 2 * r) (by simp [T])]
      have hYN := congrArg (fun w : ℤ →₀ ℂ => w (N - A0)) hY
      simp only [Finsupp.add_apply, single_apply] at hYN
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hYN
      have hO0 : ipL (O (witt P)) (N - A0) = 0 := by
        by_contra hc
        obtain ⟨A1, ha, hPN, -⟩ := hOs P (N - A0) hc
        have := Int.cast_injective ha.symm; subst this
        exact hNT (hP _ (by rwa [show N - A1 + A1 = N by ring] at hPN))
      rw [hO0, add_zero, hMB] at hYN
      simp only [T] at hYN
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hYN
      rw [show N - A0 - n = N - n - A0 by ring, show N - A0 - (n + r) = N - (n + r) - A0 by ring,
        show N - A0 - (n + 2 * r) = N - (n + 2 * r) - A0 by ring] at hYN
      rw [hbN]; push_cast at hYN ⊢; linear_combination -hYN
    · have z : ∀ p ∈ T, k' (N - p - A0) = 0 := by
        intro p hp
        simp only [k', Finsupp.filter_apply]; rw [if_neg]
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
        rw [show N - p - A0 + A0 = N - p by ring]
        rcases hp with h | h | h <;> rw [h]
        · exact hdiv
        · intro h'; exact hdiv (by have := dvd_add h' (dvd_refl r); rw [show N - (n + r) + r = N - n by ring] at this; exact this)
        · intro h'; exact hdiv (by have := dvd_add h' (dvd_mul_right r 2); rw [show N - (n + 2 * r) + r * 2 = N - n by ring] at this; exact this)
      rw [z n (by simp [T]), z (n + r) (by simp [T]), z (n + 2 * r) (by simp [T])]
      simp)
  refine ⟨k (-A0), O, hO, fun m hm => ?_⟩
  have hYm := congrArg (fun w : ℤ →₀ ℂ => w (m - A0)) hY
  have hY' : (single (n - A0) (u n) + single (n + r - A0) (u (n + r)) + single (n + 2 * r - A0) (u (n + 2 * r)))
      (m - A0) = u m := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finsupp.add_apply, single_apply]
    rcases hm with rfl | rfl | rfl <;> split_ifs <;> first | (exfalso; omega) | simp
  rw [hY', Finsupp.add_apply, hMB, ipL_apply, IsO_coef A0 b O hO, show m - A0 + A0 = m by ring,
    hPT m hm, mul_one] at hYm
  rw [hYm]
  -- only `p = m` contributes to `M(P)k` at `m - a`
  rw [Finset.sum_eq_single m]
  · simp only [sub_self, Int.cast_zero, zero_add, show m - A0 - m = -A0 by ring,
      show m - A0 + A0 - m = 0 by ring]; ring
  · intro p hp hpm
    have hkk : k (m - A0 - p) = k' (m - A0 - p) := by
      simp only [k', Finsupp.filter_apply]; rw [if_pos]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp hm
      rw [show m - A0 - p + A0 = m - p by ring]
      rcases hm with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
        first | simp | exact ⟨-1, by ring⟩ | exact ⟨1, by ring⟩ | exact ⟨-2, by ring⟩ | exact ⟨2, by ring⟩
    have hz : k' (m - A0 - p) = 0 := by
      have := hcross (m - p) (by omega)
      rw [hg, show m - p - A0 = m - A0 - p by ring] at this; exact this
    rw [hkk, hz, mul_zero]
  · intro h; exact absurd hm h

/-- Lemma lem:localinner-b, exceptional homogeneous case: `u_n = κbn + O♭(t^n)_{n-a}`. -/
theorem locB_exc (A0 : ℤ) (b : ℂ) (hb : b = 0 ∨ b = 1 ∨ b = 2) (u : ℤ → ℂ)
    (hV : ∀ n r : ℤ, 1 ≤ r → n ≤ 0 → 0 ≤ n + 2 * r →
      InV (A0:ℂ) b (single n 1 + single (n + r) 1 + single (n + 2 * r) 1)
        (single (n - A0) (u n) + single (n + r - A0) (u (n + r)) + single (n + 2 * r - A0) (u (n + 2 * r)))) :
    ∃ (κ : ℂ) (O : W →ₗ[ℂ] W), IsO (A0:ℂ) b O ∧ ∀ n, u n = κ * (b * n) + (O (L n)) (true, n - A0) := by
  have hOL : ∀ (e : ℕ) (m : ℤ), (Opow A0 e (L m)) (true, m - A0) = (m:ℂ) ^ e := by
    intro e m; rw [show L m = witt (single m 1) by simp [L], Opow_coef, show m - A0 + A0 = m by ring]; simp
  obtain ⟨bN, hbN⟩ : ∃ bN : ℕ, (bN:ℂ) = b := by
    rcases hb with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by norm_num⟩
  have fit := fun n r hr hn hn2 => triple_fit A0 b bN hbN u n r hr hn hn2 (hV n r hr hn hn2)
  -- the value `O♭(t^m)_{m-a}` for `O ∈ 𝒪`
  have Oval : ∀ O : W →ₗ[ℂ] W, IsO (A0:ℂ) b O → ∃ α β : ℂ, ∀ m : ℤ, (O (L m)) (true, m - A0) =
      (if b = 0 then α + β * m else if b = 1 then β * (m:ℂ) ^ 2 else β * (m:ℂ) ^ 3) := by
    intro O hO
    rcases hO with rfl | ⟨A1, ha, hcase⟩
    · exact ⟨0, 0, fun m => by split_ifs <;> simp⟩
    have := Int.cast_injective ha.symm; subst this
    rcases hcase with ⟨rfl, α, β, rfl⟩ | ⟨rfl, β, rfl⟩ | ⟨rfl, β, rfl⟩
    · refine ⟨α, β, fun m => ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Finsupp.add_apply, Finsupp.smul_apply,
        hOL, smul_eq_mul, if_true]; ring
    · refine ⟨0, β, fun m => ?_⟩
      simp only [LinearMap.smul_apply, Finsupp.smul_apply, hOL, smul_eq_mul]; norm_num
    · refine ⟨0, β, fun m => ?_⟩
      simp only [LinearMap.smul_apply, Finsupp.smul_apply, hOL, smul_eq_mul]; norm_num
  rcases hb with rfl | rfl | rfl
  · -- `b = 0`
    obtain ⟨α, β, h⟩ := seq0 u (by
      intro n r hr hn hn2
      obtain ⟨g0, O, hO, hT⟩ := fit n r hr hn hn2
      obtain ⟨α, β, hO'⟩ := Oval O hO
      refine ⟨α, β, ?_, ?_, ?_⟩ <;> [rw [hT n (by simp)]; rw [hT (n + r) (by simp)]; rw [hT (n + 2 * r) (by simp)]] <;>
        simp [hO'])
    refine ⟨0, α • Opow A0 0 + β • Opow A0 1, Or.inr ⟨A0, rfl, Or.inl ⟨rfl, α, β, rfl⟩⟩, fun n => ?_⟩
    rw [h n]; simp only [LinearMap.add_apply, LinearMap.smul_apply, Finsupp.add_apply,
      Finsupp.smul_apply, hOL, smul_eq_mul]; ring
  · -- `b = 1`
    obtain ⟨α, β, h⟩ := seq1 u (by
      intro n r hr hn hn2
      obtain ⟨g0, O, hO, hT⟩ := fit n r hr hn hn2
      obtain ⟨α, β, hO'⟩ := Oval O hO
      refine ⟨g0, β, ?_, ?_, ?_⟩ <;> [rw [hT n (by simp)]; rw [hT (n + r) (by simp)]; rw [hT (n + 2 * r) (by simp)]] <;>
        simp [hO'])
    refine ⟨α, β • Opow A0 2, Or.inr ⟨A0, rfl, Or.inr (Or.inl ⟨rfl, β, rfl⟩)⟩, fun n => ?_⟩
    rw [h n]; simp only [LinearMap.smul_apply, Finsupp.smul_apply, hOL, smul_eq_mul]; ring
  · -- `b = 2`
    obtain ⟨α, β, h⟩ := seq2 u (by
      intro n r hr hn hn2
      obtain ⟨g0, O, hO, hT⟩ := fit n r hr hn hn2
      obtain ⟨α, β, hO'⟩ := Oval O hO
      refine ⟨2 * g0, β, ?_, ?_, ?_⟩ <;> [rw [hT n (by simp)]; rw [hT (n + r) (by simp)]; rw [hT (n + 2 * r) (by simp)]] <;>
        simp [hO'] <;> ring)
    refine ⟨α / 2, β • Opow A0 3, Or.inr ⟨A0, rfl, Or.inr (Or.inr ⟨rfl, β, rfl⟩)⟩, fun n => ?_⟩
    rw [h n]; simp only [LinearMap.smul_apply, Finsupp.smul_apply, hOL, smul_eq_mul]; ring

end Wab
