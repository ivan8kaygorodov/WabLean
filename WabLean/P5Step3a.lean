/-
  PART 5, §2: Theorem thm:LieQAut, necessity — step (3), common part (relation (eq:qaut-I)),
  and the case `b ∉ {0,1}` (twist (T1)); with step (4) this gives the full statement for
  `b ∉ {0,1}`.
-/
import WabLean.P5Mon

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

lemma brL_eta_coef (a b : ℂ) (r : ℤ) (Q : ℤ →₀ ℂ) (M : ℤ) :
    (br a b (L r) (eta Q)) (true, M) = -((((M - r : ℤ)) : ℂ) + a + b * r) * Q (M - r) := by
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single j c =>
    simp [L, brB, single_apply]
    split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring1) | simp_all | ring1

lemma br_L_I_gen (a b : ℂ) (n m : ℤ) : br a b (L n) (I m) = (-((m:ℂ) + a + b * n)) • I (n + m) := by
  simp only [L, I, br_single, brB, mul_one, one_smul, smul_single, smul_eq_mul]

/-- relation (eq:qaut-I): `-(m+a+bn) 𝖠(I_{n+m}) = λεγ^n [L_{εn+k}, F(I_m)]`. -/
theorem qautI (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (lam γ : ℂ) (k ε : ℤ)
    (hw : ∀ n : ℤ, wpL (F (L n)) = single (ε * n + k) (lam * ε * γ ^ n)) (n m : ℤ) :
    (-((m:ℂ) + a + b * n)) • A (I (n + m)) = (lam * ε * γ ^ n) • br a b (L (ε * n + k)) (F (I m)) := by
  have hFI : F (I m) = eta (ipL (F (I m))) := by
    conv_lhs => rw [decompL (F (I m))]
    rw [F_I a b HQ A F h m, map_zero, zero_add]
  rw [← map_smul, ← br_L_I_gen, h, hFI, br_x_eta, hw,
    show single (ε * n + k) (lam * ε * γ ^ n) = (lam * ε * γ ^ n) • single (ε * n + k) (1:ℂ) by simp,
    map_smul, map_smul, LinearMap.smul_apply, show witt (single (ε * n + k) 1) = L (ε * n + k) by simp [L]]

/-- coefficient form of (eq:qaut-I) -/
theorem qautI_coef (a b : ℂ) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (lam γ : ℂ) (k ε : ℤ)
    (hw : ∀ n : ℤ, wpL (F (L n)) = single (ε * n + k) (lam * ε * γ ^ n)) (n m M : ℤ) :
    (-((m:ℂ) + a + b * n)) * (A (I (n + m))) (true, M) =
      lam * ε * γ ^ n * (-((((M - (ε * n + k) : ℤ)) : ℂ) + a + b * ((ε * n + k : ℤ) : ℂ)) *
        ipL (F (I m)) (M - (ε * n + k))) := by
  have := congrArg (fun z : W => z (true, M)) (qautI a b HQ A F h lam γ k ε hw n m)
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  rw [this]
  have hFI : F (I m) = eta (ipL (F (I m))) := by
    conv_lhs => rw [decompL (F (I m))]
    rw [F_I a b HQ A F h m, map_zero, zero_add]
  rw [hFI, brL_eta_coef, ipL_eta]

/-- coefficients of `ad p + R_v` on `t^j` -/
lemma wbv_coef (p v : ℤ →₀ ℂ) (j i : ℤ) :
    (wb p (single j 1) + lmul v (single j 1)) (j + i) = ((i:ℂ) - j) * p i + v i := by
  rw [Finsupp.add_apply, wb_antisymm, Finsupp.neg_apply, wb_coef, lmul_comm, lmul_single_left,
    show j + i - j = i by ring]
  push_cast; ring

/-! ### Case `b ∉ {0,1}` -/

/-- Step (3), case `b ∉ {0,1}`: `F(I_m) = λμγ^mI_{εm+r}`, `𝖠(I_N) = λ²μγ^NI_{εN+k+r}` with
`r + bk + a = εa`. -/
theorem step3_T1 (a b : ℂ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (HQ : HQDerG a b) (A F : W ≃ₗ[ℂ] W)
    (h : ∀ x y, A (br a b x y) = br a b (F x) (F y)) (lam γ : ℂ) (k ε : ℤ) (hl : lam ≠ 0)
    (hγ : γ ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (hw : ∀ n : ℤ, wpL (F (L n)) = single (ε * n + k) (lam * ε * γ ^ n)) :
    ∃ (μ : ℂ) (r : ℤ), μ ≠ 0 ∧ (r:ℂ) + b * k + a = ε * a ∧
      (∀ m : ℤ, F (I m) = single (true, ε * m + r) (lam * μ * γ ^ m)) ∧
      (∀ N : ℤ, A (I N) = single (true, ε * N + (k + r)) (lam ^ 2 * μ * γ ^ N)) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) * ε = 1 := by exact_mod_cast hε2
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h' := qaut_symm a b A F h
  -- (a) `G = F ad(L_0) F⁻¹`
  set G : W →ₗ[ℂ] W := F.toLinearMap ∘ₗ br a b (L 0) ∘ₗ F.symm.toLinearMap
  obtain ⟨hGI, p, v, hGw, hGI'⟩ := HQ _ G (conj_qder_W a b A F h _ _ (isQDer_ad a b (L 0)))
  obtain ⟨ν, hν⟩ := hGI' hb0 hb1
  have hGF : ∀ x, G (F x) = F (br a b (L 0) x) := by intro x; simp [G]
  have hGwpl : ∀ x, wpL (G x) = wb p (wpL x) + lmul v (wpL x) := by
    intro x; conv_lhs => rw [decompL x]
    rw [map_add, map_add, hGw, (inI_iff _).1 (hGI _), add_zero]
  -- (b),(c) `Ḡ(t^j) = -ε(j-k)t^j`, hence `p = ε`, `v = εk`
  have hbar : ∀ j : ℤ, wb p (single j 1) + lmul v (single j 1) = (-(ε:ℂ) * ((j:ℂ) - k)) • single j 1 := by
    intro j
    set n := ε * (j - k)
    have hj : ε * n + k = j := by simp only [n]; linear_combination (j - k) * hε2
    have e1 := hGwpl (F (L n))
    rw [hGF, show br a b (L 0) (L n) = (-(n:ℂ)) • L n by simp [L, brB, smul_single], map_smul,
      map_smul, hw, hj] at e1
    have hs : single j (lam * ε * γ ^ n) = (lam * ε * γ ^ n) • single j (1:ℂ) := by simp
    rw [hs, map_smul, lmul_smul_right, ← smul_add, smul_smul] at e1
    have hc : lam * ε * γ ^ n ≠ 0 := mul_ne_zero (mul_ne_zero hl hεne) (zpow_ne_zero _ hγ)
    have := congrArg (fun z => (lam * ε * γ ^ n)⁻¹ • z) e1
    simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    rw [← this]
    congr 1
    field_simp
    simp only [n]; push_cast; ring
  have hpv : p = single 0 (ε:ℂ) ∧ v = single 0 ((ε:ℂ) * k) := by
    have c : ∀ j i : ℤ, ((i:ℂ) - j) * p i + v i = if i = 0 then -(ε:ℂ) * ((j:ℂ) - k) else 0 := by
      intro j i
      rw [← wbv_coef, hbar, Finsupp.smul_apply, single_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi; simp
      · rw [if_neg (by omega), if_neg hi, mul_zero]
    constructor
    · ext i
      have c0 := c 0 i; have c1 := c 1 i
      by_cases hi : i = 0
      · subst hi; simp only [if_true] at c0 c1; rw [single_eq_same]; push_cast at c0 c1
        linear_combination c0 - c1
      · rw [if_neg hi] at c0 c1; rw [single_apply, if_neg (Ne.symm hi)]
        push_cast at c0 c1; linear_combination c0 - c1
    · ext i
      have c0 := c 0 i; have c1 := c 1 i
      by_cases hi : i = 0
      · subst hi; simp only [if_true] at c0 c1; rw [single_eq_same]; push_cast at c0 c1
        linear_combination c0 - (0:ℂ) * c1
      · rw [if_neg hi] at c0 c1; rw [single_apply, if_neg (Ne.symm hi)]
        push_cast at c0 c1; linear_combination (1 - (i:ℂ)) * c0 + (i:ℂ) * c1
  obtain ⟨rfl, rfl⟩ := hpv
  -- (d),(e) `G` is diagonal on `I`, `F(I_m)` is an eigenvector
  set Q : ℤ → (ℤ →₀ ℂ) := fun m => ipL (F (I m))
  have hFI : ∀ m, F (I m) = eta (Q m) := by
    intro m; conv_lhs => rw [decompL (F (I m))]
    rw [F_I a b HQ A F h m, map_zero, zero_add]
  have eig : ∀ m j : ℤ, Q m j ≠ 0 → -(ε:ℂ) * ((j:ℂ) + a) + ν - b * ε * k = -((m:ℂ) + a) := by
    intro m j hj
    have e := hGF (I m)
    rw [show br a b (L 0) (I m) = (-((m:ℂ) + a)) • I m by simp [L, I, brB, smul_single], map_smul,
      hFI, hν] at e
    have := congrArg (fun z : W => z (true, j)) e
    simp only [eta_apply_true, Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.neg_apply, lmul_single_left, sub_zero, DL_apply, DL_single, zero_add, Int.cast_zero,
      zero_mul, single_zero, lmul_zero_left, smul_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    apply mul_right_cancel₀ hj
    linear_combination this
  -- the support of `Q m` is `{εm + k'}`
  have hQ0 : Q 0 ≠ 0 := by
    intro h0
    have : F (I 0) = 0 := by rw [hFI, h0, map_zero]
    have := F.injective (by rw [this, map_zero] : F (I 0) = F 0)
    simp [I] at this
  obtain ⟨hk't, -⟩ := dtop_spec (Q 0) hQ0
  set k' := dtop (Q 0)
  have supp : ∀ m j : ℤ, Q m j ≠ 0 → j = ε * m + k' := by
    intro m j hj
    have e1 := eig m j hj; have e2 := eig 0 k' hk't
    have : ((j:ℂ) - k') = ε * m := by
      have : (ε:ℂ) * ((j:ℂ) - k') = m := by push_cast at e2; linear_combination -e1 + e2
      linear_combination ε * this - ((j:ℂ) - k') * (hεC - 1) - ((j:ℂ) - k') * 0
    exact_mod_cast (show (j:ℂ) = ((ε * m + k' : ℤ) : ℂ) by push_cast; linear_combination this)
  set c : ℤ → ℂ := fun m => Q m (ε * m + k')
  have hQm : ∀ m, Q m = single (ε * m + k') (c m) := by
    intro m; ext j
    by_cases hj : Q m j = 0
    · rw [hj, single_apply]; split_ifs with h0
      · subst h0; simp only [c] at hj ⊢; exact hj.symm
      · rfl
    · rw [supp m j hj]; simp [c]
  have hc0 : ∀ m, c m ≠ 0 := by
    intro m h0
    have : F (I m) = 0 := by rw [hFI, hQm, h0, single_zero, map_zero]
    have := F.injective (by rw [this, map_zero] : F (I m) = F 0)
    simp [I] at this
  -- (g) relation (R)
  set e : ℤ → ℂ := fun N => (A (I N)) (true, ε * N + k + k')
  have R : ∀ m N : ℤ, ((m:ℂ) + a + b * ((N - m : ℤ) : ℂ)) * e N =
      lam * ε * γ ^ (N - m) * (((ε * m + k' : ℤ) : ℂ) + a + b * ((ε * (N - m) + k : ℤ) : ℂ)) * c m := by
    intro m N
    have := qautI_coef a b HQ A F h lam γ k ε hw (N - m) m (ε * N + k + k')
    rw [show N - m + m = N by ring, show ε * N + k + k' - (ε * (N - m) + k) = ε * m + k' by ring] at this
    simp only [Q] at hQm
    rw [hQm m, single_eq_same] at this
    simp only [e]
    linear_combination -this
  -- normalized constants
  set et : ℤ → ℂ := fun N => γ ^ (-N) * e N
  set ct : ℤ → ℂ := fun m => γ ^ (-m) * c m
  set cc : ℂ := ε * ((k':ℂ) + a + b * k)
  have R' : ∀ m N : ℤ, ((1 - b) * m + a + b * N) * et N = lam * ct m * ((1 - b) * m + b * N + cc) := by
    intro m N
    have := R m N
    simp only [et, ct, cc]
    have hg : γ ^ (N - m) = γ ^ N * γ ^ (-m) := by rw [← zpow_add₀ hγ]; ring_nf
    have hg2 : γ ^ (-N) * γ ^ N = 1 := by rw [← zpow_add₀ hγ]; simp
    rw [hg] at this
    push_cast at this
    linear_combination γ ^ (-N) * this
      + (lam * ε * (ε * m + k' + a + b * (ε * (N - m) + k)) * γ ^ (-m) * c m) * hg2
      + (lam * γ ^ (-m) * c m * (m + b * (N - m))) * hεC
  -- `cc = a`
  have hct0 : ct 0 ≠ 0 := by simp only [ct]; exact mul_ne_zero (zpow_ne_zero _ hγ) (hc0 0)
  have q : ∀ N : ℤ, ct 0 * (b * N + cc) * ((1 - b) + a + b * N) - ct 1 * ((1 - b) + b * N + cc) * (a + b * N) = 0 := by
    intro N
    have R0 := R' 0 N; have R1 := R' 1 N
    push_cast at R0 R1
    have : lam * (ct 0 * (b * N + cc) * ((1 - b) + a + b * N) - ct 1 * ((1 - b) + b * N + cc) * (a + b * N)) = 0 := by
      linear_combination (-((1 - b) + a + b * N)) * R0 + (a + b * N) * R1
    exact (mul_eq_zero.1 this).resolve_left hl
  have hcc : cc = a := by
    have q0 := q 0; have q1 := q 1; have q2 := q 2
    push_cast at q0 q1 q2
    have key : b ^ 2 * (ct 0 * (cc - a) * (1 - b)) = 0 := by
      linear_combination ((a + b) * (a + 2 * b) / 2) * q0 - (a * (a + 2 * b)) * q1 + (a * (a + b) / 2) * q2
    have h1b : (1:ℂ) - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb1)
    have := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 hb0)
    have := (mul_eq_zero.1 this).resolve_right h1b
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hct0)
  -- two linear forms in `N` with slope `b ≠ 0` have a common non-zero value
  have twoN : ∀ α1 α2 : ℂ, ∃ N : ℤ, α1 + b * N ≠ 0 ∧ α2 + b * N ≠ 0 := by
    intro α1 α2
    by_contra hc; push Not at hc
    have root : ∀ α : ℂ, ∀ N N' : ℤ, α + b * N = 0 → α + b * N' = 0 → N = N' := by
      intro α N N' h1 h2
      have : b * ((N:ℂ) - N') = 0 := by linear_combination h1 - h2
      exact Int.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb0))
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    by_cases a0 : α1 + b * ((0:ℤ):ℂ) = 0 <;> by_cases a1 : α1 + b * ((1:ℤ):ℂ) = 0 <;>
      by_cases a2 : α1 + b * ((2:ℤ):ℂ) = 0
    all_goals first
      | (have := root _ _ _ a0 a1; omega)
      | (have := root _ _ _ a0 a2; omega)
      | (have := root _ _ _ a1 a2; omega)
      | (have := root _ _ _ (h0 a0) (h1 a1); omega)
      | (have := root _ _ _ (h0 a0) (h2 a2); omega)
      | (have := root _ _ _ (h1 a1) (h2 a2); omega)
  have etv : ∀ m N : ℤ, ((1 - b) * m + a + b * N) ≠ 0 → et N = lam * ct m := by
    intro m N hX
    have := R' m N; rw [hcc] at this
    apply mul_left_cancel₀ hX; linear_combination this
  have ctc : ∀ m, ct m = ct 0 := by
    intro m
    obtain ⟨N, h1, h2⟩ := twoN ((1 - b) * m + a) a
    have e1 := etv m N (by simpa using h1)
    have e2 := etv 0 N (by simpa using h2)
    exact mul_left_cancel₀ hl (e1.symm.trans e2)
  set μ := ct 0 / lam
  have hμ : μ ≠ 0 := div_ne_zero hct0 hl
  have cv : ∀ m, c m = lam * μ * γ ^ m := by
    intro m
    have : c m = γ ^ m * ct m := by
      simp only [ct]; rw [← mul_assoc, ← zpow_add₀ hγ]; simp
    rw [this, ctc]; simp only [μ]; field_simp
  -- good `m` for every `N`
  have goodm : ∀ N : ℤ, ∃ m : ℤ, ((1 - b) * m + a + b * N) ≠ 0 := by
    intro N
    by_cases h0 : (1 - b) * ((0:ℤ):ℂ) + a + b * N = 0
    · refine ⟨1, fun h1 => ?_⟩
      push_cast at h0 h1; exact hb1 (by linear_combination -(h1 - h0))
    · exact ⟨0, h0⟩
  have ev : ∀ N, e N = lam ^ 2 * μ * γ ^ N := by
    intro N
    obtain ⟨m, hm⟩ := goodm N
    have := etv m N hm
    rw [ctc] at this
    have h2 : e N = γ ^ N * et N := by simp only [et]; rw [← mul_assoc, ← zpow_add₀ hγ]; simp
    rw [h2, this]; simp only [μ]; field_simp
  -- the form of `𝖠(I_N)`
  have AI : ∀ N : ℤ, A (I N) = single (true, ε * N + (k + k')) (lam ^ 2 * μ * γ ^ N) := by
    intro N
    obtain ⟨m, hm⟩ := goodm N
    have hX : -((m:ℂ) + a + b * ((N - m : ℤ) : ℂ)) ≠ 0 := by
      push_cast; intro h0; apply hm; linear_combination -h0
    -- `𝖠(I_N) ∈ I`
    have hAw : wpL (A (I N)) = 0 := by
      have := qautI a b HQ A F h lam γ k ε hw (N - m) m
      rw [show N - m + m = N by ring] at this
      have h2 := congrArg wpL this
      rw [map_smul, map_smul, hFI, show br a b (L (ε * (N - m) + k)) (eta (Q m)) = br a b (witt (wpL (L (ε * (N - m) + k)))) (eta (Q m)) from br_x_eta _ _ _ _,
        (inI_iff _).1 (DI_br_wI a b _ _), smul_zero] at h2
      exact (smul_eq_zero.1 h2).resolve_left hX
    ext ⟨t, M⟩
    rcases t with _ | _
    · have := congrArg (fun z : ℤ →₀ ℂ => z M) hAw
      simp only [wpL_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      rw [this]; simp
    · by_cases hM : M = ε * N + (k + k')
      · subst hM; rw [single_eq_same, ← ev]; simp only [e]; rw [add_assoc]
      · rw [single_apply, if_neg (by intro h0; injection h0 with _ h0; exact hM h0.symm)]
        have := qautI_coef a b HQ A F h lam γ k ε hw (N - m) m M
        rw [show N - m + m = N by ring] at this
        simp only [Q] at hQm
        rw [hQm m, single_apply, if_neg (by intro h0; apply hM; first | linear_combination h0 | linear_combination -h0), mul_zero, mul_zero] at this
        exact (mul_eq_zero.1 this).resolve_left hX
  refine ⟨μ, k', hμ, ?_, fun m => ?_, AI⟩
  · simp only [cc] at hcc; linear_combination ε * hcc - ((k':ℂ) + a + b * k) * hεC
  · rw [hFI, hQm m, cv]; simp

end Wab
