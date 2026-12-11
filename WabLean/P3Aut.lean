/-
  PART 3, §6: local automorphisms of W(a,-1).
  * Lemma lem:wittlocaut;
  * inverses of σ and of exp(ad kη);
  * Lemma lem:separation with `P ∈ 𝒫` (r = nM + 1) and Corollary cor:scalar in that form;
  * Theorem thm:LieLocAut for W(a,-1) (given Corollary cor:LieAut as hypothesis `AutDescr`).
-/
import WabLean.P3TP
import WabLean.P2LocAut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.flexible false

namespace Wab
open Finsupp

/-! ### `εφ_{ε,γ}` on Laurent polynomials -/

/-- `φ_{ε,γ}(t^n) = γ^n t^{εn}`. -/
noncomputable def phiE (ε : ℤ) (γ : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun j => single (ε * j) (γ ^ j))

lemma phiE_single (ε : ℤ) (γ : ℂ) (j : ℤ) (x : ℂ) : phiE ε γ (single j x) = single (ε * j) (x * γ ^ j) := by
  simp [phiE, linearCombination_single, smul_single]

/-! ### Lemma lem:wittlocaut -/

/-- Lemma lem:wittlocaut: a linear map `T` with `T(P) = ε_Pφ_{ε_P,γ_P}(P)` for every `P`
is of the form `εφ_{ε,γ}` (every local automorphism of the Witt algebra is an automorphism). -/
theorem wittlocaut (T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
    (hT : ∀ P, ∃ (ε : ℤ) (γ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ T P = (ε:ℂ) • phiE ε γ P) :
    ∃ (E : ℤ) (γ1 : ℂ), (E = 1 ∨ E = -1) ∧ γ1 ≠ 0 ∧ ∀ P, T P = (E:ℂ) • phiE E γ1 P := by
  choose εf γf hεf hγf hTf using hT
  have mono : ∀ n : ℤ, T (single n 1) =
      single (εf (single n 1) * n) ((εf (single n 1) : ℂ) * γf (single n 1) ^ n) := by
    intro n; rw [hTf, phiE_single, smul_single]; simp
  have pair : ∀ m n : ℤ, T (single m 1) + T (single n 1) =
      (εf (single m 1 + single n 1) : ℂ) • (single (εf (single m 1 + single n 1) * m) (γf (single m 1 + single n 1) ^ m) +
        single (εf (single m 1 + single n 1) * n) (γf (single m 1 + single n 1) ^ n)) := by
    intro m n; rw [← map_add, hTf, map_add, phiE_single, phiE_single]; simp
  set E := εf (single 0 1)
  have hE : E = 1 ∨ E = -1 := hεf _
  have hE0 : εf (single 0 1) = E := rfl
  -- step 1: all signs coincide
  have sgn : ∀ n : ℤ, n ≠ 0 → εf (single n 1) = E := by
    intro n hn
    have h := pair 0 n
    rw [mono, mono] at h
    have hγn := zpow_ne_zero n (hγf (single n 1))
    have hγ := hγf (single 0 1 + single n 1)
    rcases hεf (single n 1) with h1 | h1 <;> rcases hεf (single 0 1) with h0 | h0 <;>
      rcases hεf (single 0 1 + single n 1) with h2 | h2 <;>
      rw [h1, h0, h2] at h <;> simp only [E] <;> rw [h1, h0] <;>
      (have c0 := congrArg (fun w : ℤ →₀ ℂ => w 0) h
       have c1 := congrArg (fun w : ℤ →₀ ℂ => w n) h
       have c2 := congrArg (fun w : ℤ →₀ ℂ => w (-n)) h
       simp [single_apply, hn, Ne.symm hn, show -n ≠ n by omega, show n ≠ -n by omega] at c0 c1 c2) <;>
      first | rfl | (exfalso; exact hγn c1) | (exfalso; exact hγn c2) | (exfalso; norm_num at c0; done) | (exfalso; exact hγn (by simpa using c1)) |
        (exfalso; exact hγn (by simpa using c2)) | (exfalso; simp_all) | skip
  have εall : ∀ n : ℤ, εf (single n 1) = E := by
    intro n; by_cases hn : n = 0
    · subst hn; rfl
    · exact sgn n hn
  -- step 2: `γ_n^n = γ_1^n`
  have hγ1 : γf (single 1 1) ≠ 0 := hγf _
  have gam : ∀ n : ℤ, (γf (single n 1)) ^ n = (γf (single 1 1)) ^ n := by
    intro n
    by_cases h0 : n = 0
    · subst h0; simp
    by_cases h1 : n = 1
    · subst h1; rfl
    have h := pair 1 n
    rw [mono, mono, εall, εall] at h
    have hγ := hγf (single 1 1 + single n 1)
    by_cases hm : n = -1
    · subst hm
      rcases hE with hE1 | hE1 <;> rcases hεf (single 1 1 + single (-1) 1) with h2 | h2 <;>
        rw [hE1, h2] at h <;>
        (have c1 := congrArg (fun w : ℤ →₀ ℂ => w 1) h
         have cm := congrArg (fun w : ℤ →₀ ℂ => w (-1)) h
         simp [single_apply] at c1 cm
         simp only [zpow_neg, zpow_one]
         first | (rw [cm, c1]; done) | (rw [cm, c1]; simp; done) | (rw [c1, cm]; done) |
           (rw [c1, cm]; simp; done) |
           (rw [← inv_inj, neg_eq_iff_eq_neg.1 c1, neg_eq_iff_eq_neg.1 cm, inv_neg, inv_inv]; done) |
           (rw [← inv_inj, neg_eq_iff_eq_neg.1 cm, neg_eq_iff_eq_neg.1 c1, inv_neg, inv_inv]; done) |
           (rw [← inv_inj, ← neg_inj, c1, ← inv_inj, inv_inv, ← cm, inv_neg, inv_inv]; done) |
           (simp_all; done))
    · rcases hE with hE1 | hE1 <;> rcases hεf (single 1 1 + single n 1) with h2 | h2 <;>
        rw [hE1, h2] at h <;>
        (have c1 := congrArg (fun w : ℤ →₀ ℂ => w 1) h
         have cm1 := congrArg (fun w : ℤ →₀ ℂ => w (-1)) h
         have cn := congrArg (fun w : ℤ →₀ ℂ => w n) h
         have cnn := congrArg (fun w : ℤ →₀ ℂ => w (-n)) h
         simp [single_apply, h1, Ne.symm h1, hm, show (1:ℤ) ≠ -n by omega, show -n ≠ 1 by omega,
           show n ≠ -n by omega, show -n ≠ n by omega, show (-1:ℤ) ≠ n by omega,
           show n ≠ -1 by omega, show (-1:ℤ) ≠ -n by omega, show -n ≠ -1 by omega] at c1 cm1 cn cnn) <;>
        first
        | (rw [cn, c1]; done)
        | (rw [cnn, cm1]; done)
        | (simp_all; done)
        | (exfalso; simp_all)
  refine ⟨E, γf (single 1 1), hE, hγ1, fun P => ?_⟩
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, map_add, smul_add]
  | single n x =>
    rw [show single n x = x • single n 1 by simp, map_smul, mono, εall, gam, map_smul, phiE_single,
      smul_single, smul_single, smul_single]
    congr 1; ring


/-! ### `σ` and `exp(ad kη)`: Witt parts and inverses -/

lemma sig_witt (ε s : ℤ) (γ μ : ℂ) (P : ℤ →₀ ℂ) :
    sig ε s γ μ (witt P) = witt ((ε:ℂ) • phiE ε γ P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, smul_add]
  | single n c => simp [sigB, phiE_single, smul_single]; ring_nf

lemma sig_eta_I (ε s : ℤ) (γ μ : ℂ) (Q : ℤ →₀ ℂ) : DI (sig ε s γ μ (eta Q)) = sig ε s γ μ (eta Q) := by
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n c => simp [sigB]

lemma sig_inv_left (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hμ : μ ≠ 0) (x : W) :
    sig ε (-ε * s) (γ ^ (-ε)) (μ⁻¹ * γ ^ (ε * s)) (sig ε s γ μ x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single i c =>
    rcases hε with rfl | rfl <;> obtain ⟨_|_, n⟩ := i <;> simp [sigB] <;> congr 1 <;>
      (try simp only [zpow_add₀ hγ, zpow_neg, zpow_sub₀ hγ, zpow_one, inv_inv]) <;> field_simp

lemma sig_inv_right (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hμ : μ ≠ 0) (x : W) :
    sig ε s γ μ (sig ε (-ε * s) (γ ^ (-ε)) (μ⁻¹ * γ ^ (ε * s)) x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single i c =>
    rcases hε with rfl | rfl <;> obtain ⟨_|_, n⟩ := i <;> simp [sigB] <;> congr 1 <;>
      (try simp only [zpow_add₀ hγ, zpow_neg, zpow_sub₀ hγ, zpow_one, inv_inv]) <;> field_simp

lemma br_eta_eta_x (a : ℂ) (k : ℤ →₀ ℂ) (x : W) : br a (-1) (eta k) (br a (-1) (eta k) x) = 0 := by
  have : ∀ k' : ℤ →₀ ℂ, br a (-1) (eta k) (br a (-1) (eta k') x) = 0 := by
    intro k'
    wind k i c => wind k' j d => wind x l e => obtain ⟨_|_, m⟩ := l <;> simp [brB]
  exact this k

lemma Ek_inv (a : ℂ) (k : ℤ →₀ ℂ) (x : W) : Ek a (-k) (Ek a k x) = x := by
  simp only [Ek, LinearMap.add_apply, LinearMap.id_apply, map_neg, map_add, LinearMap.neg_apply,
    br_eta_eta_x]; abel

lemma Ek_inv' (a : ℂ) (k : ℤ →₀ ℂ) (x : W) : Ek a k (Ek a (-k) x) = x := by
  have := Ek_inv a (-k) x; rwa [neg_neg] at this

lemma isAutW_comp (a : ℂ) (f g : W →ₗ[ℂ] W) (hf : IsAutW a f) (hg : IsAutW a g) : IsAutW a (f ∘ₗ g) :=
  ⟨fun x y => by simp only [LinearMap.comp_apply]; rw [hg.1, hf.1], hf.2.comp hg.2⟩

lemma isAutW_of_inv (a : ℂ) (f g : W →ₗ[ℂ] W) (hf : IsAut a (-1) f)
    (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) : IsAutW a f :=
  ⟨hf, Function.bijective_iff_has_inverse.2 ⟨g, h1, h2⟩⟩

lemma isAutW_sig (a : ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hμ : μ ≠ 0)
    (hs : (s:ℂ) + a = ε * a) : IsAutW a (sig ε s γ μ) :=
  isAutW_of_inv a _ _ (fun x y => sigma_hom a (-1) ε s γ μ hε hs hγ x y)
    (sig_inv_left ε s γ μ hε hγ hμ) (sig_inv_right ε s γ μ hε hγ hμ)

lemma isAutW_Ek (a : ℂ) (k : ℤ →₀ ℂ) : IsAutW a (Ek a k) :=
  isAutW_of_inv a _ (Ek a (-k)) (aut_exp_ad a (-1) k) (Ek_inv a k) (Ek_inv' a k)

lemma Ek_witt (a : ℂ) (k P : ℤ →₀ ℂ) : Ek a k (witt P) = witt P + eta (MopB a P k) := by
  simp [Ek, br_eq_eta]

lemma Ek_eta (a : ℂ) (k Q : ℤ →₀ ℂ) : Ek a k (eta Q) = eta Q := by simp [Ek, br_II]


/-! ### Lemma lem:separation in general form, and with `P ∈ 𝒫` -/

theorem separation_gen (a : ℂ) (S : Finset ℤ) (n r : ℤ) (hnpos : 0 < n)
    (hn0 : (∑ N ∈ S, ‖(N:ℂ) + a‖ : ℝ) < n) (hr3 : 3 * n ≤ r) (hrD : 2 * (∑ N ∈ S, |N|) < r) :
    ∀ Y k : ℤ →₀ ℂ, Y.support ⊆ S → MopB a (single n 1 + single (n + r) 1) k = Y → Y = 0 := by
  set Bs : ℝ := ∑ N ∈ S, ‖(N:ℂ) + a‖
  set Ds : ℤ := ∑ N ∈ S, |N|
  have hBs : ∀ N ∈ S, ‖(N:ℂ) + a‖ ≤ Bs := fun N hN =>
    Finset.single_le_sum (f := fun N : ℤ => ‖(N:ℂ) + a‖) (fun _ _ => norm_nonneg _) hN
  have hDs : ∀ N ∈ S, |N| ≤ Ds := fun N hN =>
    Finset.single_le_sum (f := fun N : ℤ => |N|) (fun _ _ => abs_nonneg _) hN
  have hDs0 : 0 ≤ Ds := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hr : 0 < r := by omega
  intro Y k hY hk
  ext N
  by_cases hN : N ∈ S
  swap
  · simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra h; exact hN (hY (by simpa using h))
  set A : ℂ := (N:ℂ) + a - 2 * n
  -- `A + m r ≠ 0` for all integers m
  have hA : ∀ m : ℤ, A + m * r ≠ 0 := by
    intro m hm
    have hAn : ‖A‖ < r := by
      calc ‖A‖ ≤ ‖(N:ℂ) + a‖ + ‖(2 * n : ℂ)‖ := norm_sub_le _ _
        _ = ‖(N:ℂ) + a‖ + 2 * n := by
            rw [show (2 * n : ℂ) = ((2 * n : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast]
            push_cast; rw [abs_of_pos (by positivity)]
        _ < r := by
            have := hBs N hN
            have : (3 * n : ℝ) ≤ r := by exact_mod_cast hr3
            linarith
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Int.cast_zero, zero_mul, add_zero, A] at hm
      have : ‖(N:ℂ) + a‖ = 2 * n := by
        rw [show (N:ℂ) + a = ((2 * n : ℤ) : ℂ) by push_cast; linear_combination hm,
          Complex.norm_intCast]
        push_cast; rw [abs_of_pos (by positivity)]
      have := hBs N hN; have : (0:ℝ) < n := by exact_mod_cast hnpos
      linarith
    · have hAeq : A = -((m * r : ℤ) : ℂ) := by push_cast; linear_combination hm
      have := norm_int_mul_ge m r hr hm0
      rw [hAeq, norm_neg] at hAn; linarith
  -- restrict `k` to the residue class of `N - n` modulo `r`
  set j := N - n
  set k' : ℤ →₀ ℂ := k.filter (fun i => r ∣ i - j)
  have hk' : br a (-1) (eta k') (L n + L (n + r)) = Y N • I (n + j) + (0:ℂ) • I (n + r + j) := by
    ext ⟨t, M⟩
    rcases t with _ | _
    · simp [br_eta_L_false, I]
    · simp only [map_add, Finsupp.add_apply, br_eta_L_true, I, Finsupp.smul_apply, single_apply,
        smul_eq_mul, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero, zero_mul, ite_self,
        add_zero]
      have hMY := congrArg (fun w : ℤ →₀ ℂ => w M) hk
      simp only [MopB_apply] at hMY
      have ew : witt (single n 1 + single (n + r) 1) = L n + L (n + r) := by simp [L]
      rw [ew] at hMY
      simp only [map_add, Finsupp.add_apply, br_eta_L_true] at hMY
      by_cases hdiv : r ∣ M - N
      · have f1 : k' (M - n) = k (M - n) := by
          simp only [k', Finsupp.filter_apply]; rw [if_pos]; simp only [j]
          rw [show M - n - (N - n) = M - N by ring]; exact hdiv
        have f2 : k' (M - (n + r)) = k (M - (n + r)) := by
          simp only [k', Finsupp.filter_apply]; rw [if_pos]; simp only [j]
          rw [show M - (n + r) - (N - n) = M - N - r by ring]; exact dvd_sub hdiv dvd_rfl
        rw [f1, f2, hMY]
        by_cases hMN : M = N
        · subst hMN; simp [j]
        · rw [if_neg (by simp only [j]; omega)]
          by_contra hYM
          have hMS : M ∈ S := hY (by simpa using hYM)
          obtain ⟨q, hq⟩ := hdiv
          have hq0 : q ≠ 0 := by intro h0; apply hMN; rw [h0, mul_zero] at hq; omega
          have h1 := hDs M hMS; have h2 := hDs N hN
          have : r ≤ |M - N| := by rw [hq, abs_mul, abs_of_pos hr]; have := Int.one_le_abs hq0; nlinarith
          have : |M - N| ≤ |M| + |N| := abs_sub _ _
          omega
      · have f1 : k' (M - n) = 0 := by
          simp only [k', Finsupp.filter_apply]; rw [if_neg]; simp only [j]
          rw [show M - n - (N - n) = M - N by ring]; exact hdiv
        have f2 : k' (M - (n + r)) = 0 := by
          simp only [k', Finsupp.filter_apply]; rw [if_neg]; simp only [j]
          rw [show M - (n + r) - (N - n) = M - N - r by ring]
          intro h'; exact hdiv (by have := dvd_add h' (dvd_refl r); simpa using this)
        rw [f1, f2]; simp only [mul_zero, add_zero]
        rw [if_neg]; simp only [j]; intro h'; apply hdiv; rw [show M - N = 0 by omega]; exact dvd_zero r
  have tp := (lem_twopoint a (-1) j n (n + r) (by omega) (Y N) 0 k' hk').2
  simp only at tp
  have := tp (by
      intro l _ _; have := hA l; simp only [j, A] at this ⊢; push_cast
      intro h'; apply this; linear_combination h')
    (by
      intro l _; have := hA (l - 1); simp only [j, A] at this ⊢; push_cast
      intro h'; apply this; push_cast; linear_combination h')
  simp only [zero_mul] at this
  have hc' : (j:ℂ) + a + (-1) * ((n + r : ℤ) : ℂ) + (0:ℤ) * ((n + r - n : ℤ) : ℂ) ≠ 0 := by
    have := hA (-1); simp only [j, A] at this ⊢; push_cast; intro h'; apply this; push_cast
    linear_combination h'
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 this).resolve_right hc'


/-- Lemma lem:separation with `r = nM + 1`, `n > 0` (so that `P = t^n + t^{n+r} ∈ 𝒫`). -/
theorem separation2 (a : ℂ) (S : Finset ℤ) :
    ∃ n M : ℤ, 0 < n ∧ 0 < M ∧ ∀ Y k : ℤ →₀ ℂ, Y.support ⊆ S →
      MopB a (single n 1 + single (n + (n * M + 1)) 1) k = Y → Y = 0 := by
  set Bs : ℝ := ∑ N ∈ S, ‖(N:ℂ) + a‖
  set Ds : ℤ := ∑ N ∈ S, |N|
  have hDs0 : 0 ≤ Ds := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set n : ℤ := (⌈Bs⌉₊ : ℤ) + 1
  have hn0 : (Bs:ℝ) < n := by have := Nat.le_ceil Bs; simp only [n]; push_cast; linarith
  have hnpos : 0 < n := by simp only [n]; omega
  refine ⟨n, 3 + 2 * Ds, hnpos, by omega, separation_gen a S n (n * (3 + 2 * Ds) + 1) hnpos hn0
    (by nlinarith) (by nlinarith)⟩

/-- Corollary cor:scalar with test polynomials in `𝒫`. -/
theorem scalar2 (a : ℂ) (H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
    (h : ∀ Q : ℤ →₀ ℂ, ∀ n M : ℤ, 0 < n → 0 < M →
      ∃ ν : ℂ, ∃ k, MopB a (single n 1 + single (n + (n * M + 1)) 1) k = H Q - ν • Q) :
    ∃ ν0 : ℂ, ∀ Q, H Q = ν0 • Q := by
  have loc : ∀ Q, ∃ ν : ℂ, H Q = ν • Q := by
    intro Q
    obtain ⟨n, M, hn, hM, hsep⟩ := separation2 a ((H Q).support ∪ Q.support)
    obtain ⟨ν, k, hk⟩ := h Q n M hn hM
    refine ⟨ν, ?_⟩
    have := hsep (H Q - ν • Q) k (by
      intro N hN; simp only [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply] at hN
      simp only [Finset.mem_union, Finsupp.mem_support_iff]
      by_contra hc; push_neg at hc; apply hN; rw [hc.1, hc.2]; simp) hk
    exact sub_eq_zero.1 this
  obtain ⟨ν0, h0⟩ := loc (single 0 1)
  refine ⟨ν0, ?_⟩
  have hj : ∀ j, H (single j 1) = ν0 • single j 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; exact h0
    obtain ⟨νj, hνj⟩ := loc (single j 1)
    obtain ⟨μ, hμ⟩ := loc (single 0 1 + single j 1)
    rw [map_add, h0, hνj] at hμ
    have e0 := congrArg (fun w : ℤ →₀ ℂ => w 0) hμ
    have ej := congrArg (fun w : ℤ →₀ ℂ => w j) hμ
    simp [single_apply, hj0, Ne.symm hj0] at e0 ej
    rw [hνj, ej, ← e0]
  intro Q
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, smul_add]
  | single j x => rw [show single j x = x • single j 1 by simp, map_smul, hj, smul_comm]

/-- `εφ_{ε,γ}(t^n + t^{n+r}) = t^n + t^{n+r}` with `n > 0`, `r = nM + 1` forces `ε = γ = 1`. -/
lemma fix_P (n M : ℤ) (hn : 0 < n) (hM : 0 < M) (ε : ℤ) (γ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (h : (ε:ℂ) • phiE ε γ (single n 1 + single (n + (n * M + 1)) 1) = single n 1 + single (n + (n * M + 1)) 1) :
    ε = 1 ∧ γ = 1 := by
  rw [map_add, phiE_single, phiE_single, smul_add, smul_single, smul_single] at h
  have hr : 0 < n * M + 1 := by nlinarith
  rcases hε with rfl | rfl
  · refine ⟨rfl, ?_⟩
    have c1 := congrArg (fun w : ℤ →₀ ℂ => w n) h
    have c2 := congrArg (fun w : ℤ →₀ ℂ => w (n + (n * M + 1))) h
    simp [single_apply, show n ≠ n + (n * M + 1) by omega, show n + (n * M + 1) ≠ n by omega] at c1 c2
    rw [zpow_add₀ hγ, c1, one_mul, zpow_add₀ hγ, zpow_one, zpow_mul, c1, one_zpow, one_mul] at c2
    exact c2
  · exfalso
    have c1 := congrArg (fun w : ℤ →₀ ℂ => w n) h
    simp [single_apply, show -1 * n ≠ n by omega, show -1 * (n + (n * M + 1)) ≠ n by omega] at c1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at c1
    norm_num at c1


/-! ### Theorem thm:LieLocAut, `b = -1` -/

lemma phiE_one (P : ℤ →₀ ℂ) : phiE 1 1 P = P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg]
  | single n c => simp [phiE_single]

lemma Ek_I (a : ℂ) (k : ℤ →₀ ℂ) (z : W) (hz : DI z = z) : Ek a k z = z := by
  rw [DI_eq_eta] at hz; rw [← hz, Ek_eta]

lemma sig_one_eta (μ : ℂ) (Q : ℤ →₀ ℂ) : sig 1 0 1 μ (eta Q) = μ • eta Q := by
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, smul_add]
  | single n c => simp [sigB, smul_single, mul_comm]

lemma sig_one_witt (μ : ℂ) (P : ℤ →₀ ℂ) : sig 1 0 1 μ (witt P) = witt P := by
  rw [sig_witt, phiE_one]; simp

lemma aut_witt (a : ℂ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (P : ℤ →₀ ℂ) :
    Ek a k (sig ε s γ μ (witt P)) = witt ((ε:ℂ) • phiE ε γ P) + eta (MopB a ((ε:ℂ) • phiE ε γ P) k) := by
  rw [sig_witt, Ek_witt]

lemma aut_eta (a : ℂ) (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (Q : ℤ →₀ ℂ) :
    Ek a k (sig ε s γ μ (eta Q)) = sig ε s γ μ (eta Q) := Ek_I a k _ (sig_eta_I ε s γ μ Q)

/-- Theorem thm:LieLocAut, `b = -1`: every local automorphism of `W(a,-1)` is an automorphism
(given the description of `Aut W(a,-1)`, Corollary cor:LieAut, as hypothesis `HAut`). -/
theorem lieLocAut (a : ℂ) (HAut : AutDescr a) (Δ : W →ₗ[ℂ] W)
    (hΔ : ∀ x, ∃ f : W →ₗ[ℂ] W, IsAutW a f ∧ Δ x = f x) : IsAutW a Δ := by
  -- every local automorphism is pointwise `exp(ad kη)σ`
  have form : ∀ (E : W →ₗ[ℂ] W), (∀ x, ∃ f : W →ₗ[ℂ] W, IsAutW a f ∧ E x = f x) → ∀ x,
      ∃ (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ), (ε = 1 ∨ ε = -1) ∧ γ ≠ 0 ∧ (s:ℂ) + a = ε * a ∧
        IsAutW a (Ek a k ∘ₗ sig ε s γ μ) ∧ E x = Ek a k (sig ε s γ μ x) := by
    intro E hE x
    obtain ⟨f, hf, hx⟩ := hE x
    obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, rfl⟩ := HAut f hf
    exact ⟨k, ε, s, γ, μ, hε, hγ, hs, hf, hx⟩
  have wpart_aut : ∀ (k : ℤ →₀ ℂ) (ε s : ℤ) (γ μ : ℂ) (P : ℤ →₀ ℂ),
      wpL (Ek a k (sig ε s γ μ (witt P))) = (ε:ℂ) • phiE ε γ P := by
    intro k ε s γ μ P; rw [aut_witt]; simp
  -- step 1: the Witt part
  set T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := wpL ∘ₗ Δ ∘ₗ witt
  obtain ⟨E, γ1, hE, hγ1, hTE⟩ := wittlocaut T (by
    intro P
    obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, -, hx⟩ := form Δ hΔ (witt P)
    exact ⟨ε, γ, hε, hγ, by simp only [T, LinearMap.comp_apply, hx, wpart_aut]⟩)
  -- an integer `s₀` with `s₀ + a = Ea`
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℤ, (s0:ℂ) + a = E * a := by
    rcases hE with rfl | rfl
    · exact ⟨0, by simp⟩
    · obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, -, hx⟩ := form Δ hΔ (witt (single 1 1))
      have h1 := hTE (single 1 1)
      simp only [T, LinearMap.comp_apply, hx, wpart_aut, phiE_single] at h1
      rcases hε with rfl | rfl
      · exfalso
        have := congrArg (fun w : ℤ →₀ ℂ => w (-1)) h1
        simp [single_apply] at this
        first | exact hγ1 this | exact hγ1 this.symm | exact hγ1 (by simpa using this) | exact hγ1 (by simpa using this.symm) | simp_all
      · exact ⟨s, hs⟩
  have hs0' : ((-E * s0 : ℤ) : ℂ) + a = E * a := by
    rcases hE with rfl | rfl <;> push_cast at hs0 ⊢ <;>
      first | linear_combination hs0 | linear_combination -hs0
  set σ0 := sig E s0 γ1 1
  set σ0i := sig E (-E * s0) (γ1 ^ (-E)) ((1:ℂ)⁻¹ * γ1 ^ (E * s0))
  have hσ0 : IsAutW a σ0 := isAutW_sig a E s0 γ1 1 hE hγ1 one_ne_zero hs0
  have hσ0i : IsAutW a σ0i := isAutW_sig a E (-E * s0) _ _ hE (zpow_ne_zero _ hγ1)
    (by simp [zpow_ne_zero _ hγ1]) hs0'
  have inv1 : ∀ x, σ0i (σ0 x) = x := sig_inv_left E s0 γ1 1 hE hγ1 one_ne_zero
  have inv2 : ∀ x, σ0 (σ0i x) = x := sig_inv_right E s0 γ1 1 hE hγ1 one_ne_zero
  -- step 2: `Δ₁ = σ₀⁻¹Δ` fixes Witt parts
  set Δ1 := σ0i ∘ₗ Δ
  have hΔ1 : ∀ x, ∃ f : W →ₗ[ℂ] W, IsAutW a f ∧ Δ1 x = f x := by
    intro x; obtain ⟨f, hf, hx⟩ := hΔ x
    exact ⟨σ0i ∘ₗ f, isAutW_comp a _ _ hσ0i hf, by simp [Δ1, hx]⟩
  have hW1 : ∀ P, wpL (Δ1 (witt P)) = P := by
    intro P
    have hT := hTE P
    simp only [T, LinearMap.comp_apply] at hT
    have hdec := decompL (Δ (witt P))
    rw [hT] at hdec
    have e : witt ((E:ℂ) • phiE E γ1 P) = σ0 (witt P) := by rw [sig_witt]
    simp only [Δ1, LinearMap.comp_apply]
    rw [hdec, map_add, e, inv1, map_add, wpL_witt, wpL_of_I _ (sig_eta_I _ _ _ _ _), add_zero]
  -- step 3: the `I`-part on Witt elements
  set U : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := ipL ∘ₗ Δ1 ∘ₗ witt
  obtain ⟨k0, hk0⟩ := localinner a U (by
    intro P
    obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, -, hx⟩ := form Δ1 hΔ1 (witt P)
    have hw := hW1 P
    rw [hx, wpart_aut] at hw
    refine ⟨k, ?_⟩
    simp only [U, LinearMap.comp_apply, hx, aut_witt, hw, map_add, ipL_witt, ipL_eta, zero_add])
  set Δ2 := Ek a (-k0) ∘ₗ Δ1
  have hΔ2 : ∀ x, ∃ f : W →ₗ[ℂ] W, IsAutW a f ∧ Δ2 x = f x := by
    intro x; obtain ⟨f, hf, hx⟩ := hΔ1 x
    exact ⟨Ek a (-k0) ∘ₗ f, isAutW_comp a _ _ (isAutW_Ek a (-k0)) hf, by simp [Δ2, hx]⟩
  have hP2 : ∀ P, Δ2 (witt P) = witt P := by
    intro P
    have hu := hk0 P
    simp only [U, LinearMap.comp_apply] at hu
    have hdec := decompL (Δ1 (witt P))
    rw [hW1, hu, ← Ek_witt] at hdec
    simp only [Δ2, LinearMap.comp_apply]; rw [hdec, Ek_inv]
  have hQ2 : ∀ Q, Δ2 (eta Q) = eta (ipL (Δ2 (eta Q))) := by
    intro Q
    obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, -, hx⟩ := form Δ2 hΔ2 (eta Q)
    have hI : DI (Δ2 (eta Q)) = Δ2 (eta Q) := by rw [hx, aut_eta, sig_eta_I]
    rw [← DI_eq_eta, hI]
  -- step 4: the `I`-part on `I` is scalar
  set H : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := ipL ∘ₗ Δ2 ∘ₗ eta
  obtain ⟨μ0, hμ0s⟩ := scalar2 a H (by
    intro Q n M hn hM
    set P : ℤ →₀ ℂ := single n 1 + single (n + (n * M + 1)) 1
    obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, -, hx⟩ := form Δ2 hΔ2 (witt P + eta Q)
    have hlhs : Δ2 (witt P + eta Q) = witt P + eta (H Q) := by
      rw [map_add, hP2, hQ2]; rfl
    rw [hlhs, map_add (sig ε s γ μ), map_add (Ek a k), aut_witt, aut_eta] at hx
    have hw := congrArg wpL hx
    simp only [map_add, wpL_witt, wpL_eta, add_zero, wpL_of_I _ (sig_eta_I _ _ _ _ _)] at hw
    obtain ⟨rfl, rfl⟩ := fix_P n M hn hM ε γ hε hγ hw.symm
    have hs00 : s = 0 := by exact_mod_cast (show (s:ℂ) = 0 by linear_combination hs)
    subst hs00
    simp only [phiE_one, Int.cast_one, one_smul, sig_one_eta] at hx
    have hi := congrArg ipL hx
    simp only [map_add, map_smul, ipL_witt, ipL_eta, zero_add] at hi
    refine ⟨μ, k, ?_⟩
    change MopB a P k = H Q - μ • Q
    rw [hi]; abel)
  have hμ0 : μ0 ≠ 0 := by
    intro h0
    obtain ⟨f, hf, hx⟩ := hΔ2 (eta (single 0 1))
    have e := hμ0s (single 0 1)
    simp only [H, LinearMap.comp_apply] at e
    have : f (eta (single 0 1)) = 0 := by rw [← hx, hQ2, e, h0, zero_smul, map_zero]
    have hinj := hf.2.1
    have : eta (single 0 1) = 0 := hinj (by rw [this, map_zero])
    have := congrArg (fun w : W => w (true, 0)) this
    simp at this
  have hΔ2eq : ∀ x, Δ2 x = sig 1 0 1 μ0 x := by
    intro x
    rw [decompL x, map_add, map_add, hP2, hQ2, sig_one_witt, sig_one_eta]
    have e := hμ0s (ipL x)
    simp only [H, LinearMap.comp_apply] at e
    rw [e, map_smul]
  -- conclusion
  have hΔeq : Δ = σ0 ∘ₗ Ek a k0 ∘ₗ sig 1 0 1 μ0 := by
    refine LinearMap.ext (fun x => ?_)
    simp only [LinearMap.comp_apply]
    rw [← hΔ2eq]
    simp only [Δ2, Δ1, LinearMap.comp_apply]
    rw [Ek_inv', inv2]
  rw [hΔeq]
  exact isAutW_comp a _ _ hσ0 (isAutW_comp a _ _ (isAutW_Ek a k0)
    (isAutW_sig a 1 0 1 μ0 (Or.inl rfl) one_ne_zero hμ0 (by simp)))

end Wab
