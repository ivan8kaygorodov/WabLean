/-
  PART 4, §5 (remaining parts).
  * Theorem thm:TPQAut (C): the criterion "iff" (twist (T3), `⋆_B`); (A), (B), (C) with the
    components `N`, `N'`, `Φ`, `Φ'` of the general quasi-automorphism;
    (D): explicit form (`k = 0`, `K = -D_a²K₂`, `𝖠(w) = (μγ^{-a})²w`).
  * Corollary cor:TPAut (B) ("iff").
-/
import WabLean.P4Der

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

/-! ### An element of `I` killed by `D_a(· t^j)` and `D_a(· t^{j+1})` is zero -/

lemma DI_st_L (z : W) (j : ℤ) : DI (st z (L j)) = st (DI z) (L j) := by
  wind z i c => obtain ⟨_|_, n⟩ := i <;> simp [L, stB]

lemma L_mul (i j : ℤ) : st (L i) (L j) = L (i + j) := by simp [L, stB]

lemma I_zero_of_Da2 (a : ℂ) (C : W) (hC : DI C = C) (j : ℤ) (h0 : Da a (st C (L j)) = 0)
    (h1 : Da a (st C (L (j + 1))) = 0) : C = 0 := by
  have hC' : DI (st C (L j)) = st C (L j) := by rw [DI_st_L, hC]
  have e : st (st C (L j)) (L 1) = st C (L (j + 1)) := by rw [st_assoc, L_mul]
  have := Da_inj_I a _ hC' h0 (by rw [e]; exact h1)
  rw [← st_L_cancel C j, this, map_zero, LinearMap.zero_apply]

lemma sig_I (ε s : ℤ) (γ μ : ℂ) (z : W) : DI (sig ε s γ μ (DI z)) = sig ε s γ μ (DI z) := by
  wind z i c => obtain ⟨_|_, n⟩ := i <;> simp [sigB]

/-! ### Theorem thm:TPQAut (C), the criterion -/

lemma T3_L0_L0 (γ μ lam : ℂ) (ε k e : ℤ) (hε : ε = 1 ∨ ε = -1) :
    st (T3 γ μ lam ε k e (L 0)) (T3 γ μ lam ε k e (L 0)) = (lam ^ 2) • L (2 * k) := by
  rcases hε with rfl | rfl <;> simp [T3, L, stB] <;> ring_nf

lemma T3_L0_L1 (γ μ lam : ℂ) (ε k e : ℤ) (hε : ε = 1 ∨ ε = -1) :
    st (T3 γ μ lam ε k e (L 0)) (T3 γ μ lam ε k e (L ε)) = (lam ^ 2 * γ ^ ε) • L (2 * k + 1) := by
  rcases hε with rfl | rfl <;> simp [T3, L, stB] <;> ring_nf

/-- Theorem thm:TPQAut (C): the twist (T3) is a quasi-automorphism of `(W(a,1), ⋆_B)` iff
`εμ t^e B(γt^ε) = λ t^k B`, i.e. `σ_{ε,e-k,γ,εμ}(Bη) = λBη`. -/
theorem TPQAut_C (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hl : lam ≠ 0) (hg : ∀ m : ℤ, g m * ((m:ℂ) + a) = 1) (B : ℤ →₀ ℂ) :
    (∀ x y, T3' a lam γ μ ε k e g (starB a B x y) =
        starB a B (T3 γ μ lam ε k e x) (T3 γ μ lam ε k e y)) ↔
      sig ε (e - k) γ (ε * μ) (eta B) = lam • eta B := by
  have id := TPQAut_C_identity a lam γ μ ε k e g hε hγ hl hg B
  constructor
  · intro h
    set C := lam⁻¹ • sig ε (e - k) γ (ε * μ) (eta B) - eta B
    have hC : DI C = C := by simp only [C, map_sub, map_smul, sig_eta_I, DI_eta]
    have hZ : ∀ x y, Da a (st C (st (T3 γ μ lam ε k e x) (T3 γ μ lam ε k e y))) = 0 := by
      intro x y
      have := h x y
      rw [starB_apply, starB_apply, id] at this
      simp only [C, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, this, sub_self]
    have h0 := hZ (L 0) (L 0)
    have h1 := hZ (L 0) (L ε)
    rw [T3_L0_L0 γ μ lam ε k e hε, map_smul, map_smul, smul_eq_zero] at h0
    rw [T3_L0_L1 γ μ lam ε k e hε, map_smul, map_smul, smul_eq_zero] at h1
    have hC0 := I_zero_of_Da2 a C hC (2 * k) (h0.resolve_left (pow_ne_zero 2 hl))
      (h1.resolve_left (mul_ne_zero (pow_ne_zero 2 hl) (zpow_ne_zero _ hγ)))
    have := congrArg (fun z : W => lam • z) (sub_eq_zero.1 hC0)
    simpa [smul_smul, mul_inv_cancel₀ hl] using this
  · intro h x y
    rw [starB_apply, starB_apply, id, h, map_smul, LinearMap.smul_apply, map_smul, smul_smul,
      inv_mul_cancel₀ hl, one_smul]

/-! ### Theorem thm:TPQAut (A)–(C) with the components `N`, `N'`, `Φ`, `Φ'` -/

lemma T1'_I (lam γ μ : ℂ) (ε k r : ℤ) (z : W) : DI (T1' lam γ μ ε k r (DI z)) = T1' lam γ μ ε k r (DI z) := by
  wind z i c => obtain ⟨_|_, n⟩ := i <;> simp [T1']
lemma T2'_I (lam γ μ : ℂ) (ε k e : ℤ) (z : W) : DI (T2' lam γ μ ε k e (DI z)) = T2' lam γ μ ε k e (DI z) := by
  wind z i c => obtain ⟨_|_, n⟩ := i <;> simp [T2']
lemma T3'_I (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (z : W) :
    DI (T3' a lam γ μ ε k e g (DI z)) = T3' a lam γ μ ε k e g (DI z) := by
  wind z i c => obtain ⟨_|_, n⟩ := i <;> simp [T3']

/-- products `·_B` and `⋆_B` only see the Witt parts -/
lemma dotB_add_I (B : ℤ →₀ ℂ) (x y n n' : W) (hn : DI n = n) (hn' : DI n' = n') :
    st (eta B) (st (x + n) (y + n')) = st (eta B) (st x y) := by
  have h1 : ∀ z, st (eta B) (st (DI n) z) = 0 := fun z => dotB_I_left B n z
  have h2 : ∀ z, st (eta B) (st z (DI n')) = 0 := fun z => by rw [st_comm z]; exact dotB_I_left B n' z
  rw [← hn, ← hn']
  simp only [map_add, LinearMap.add_apply, h1, h2, add_zero]

/-- Theorem thm:TPQAut (A) for the general form `(𝖠,F) = ((id+N')Θ', (id+N)Θ)`, `Θ` of type (T1),
where `N` takes values in `I` and `N'` vanishes on `I`. -/
theorem TPQAut_A_full (lam γ μ : ℂ) (ε k r : ℤ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (hl : lam ≠ 0)
    (B : ℤ →₀ ℂ) (N N' : W →ₗ[ℂ] W) (hN : ∀ x, DI (N x) = N x) (hN' : ∀ x, N' (DI x) = 0) :
    (∀ x y, (LinearMap.id + N' : W →ₗ[ℂ] W) (T1' lam γ μ ε k r (dotB B x y)) =
        dotB B ((LinearMap.id + N : W →ₗ[ℂ] W) (T1 lam γ μ ε k r x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (T1 lam γ μ ε k r y))) ↔
      sig ε (r - k) γ μ (eta B) = eta B := by
  rw [← TPQAut_A lam γ μ ε k r hε hγ hl B]
  have eL : ∀ x y, (LinearMap.id + N' : W →ₗ[ℂ] W) (T1' lam γ μ ε k r (dotB B x y)) = T1' lam γ μ ε k r (dotB B x y) := by
    intro x y
    have hI : dotB B x y = DI (dotB B x y) := (dotB_in_I B x y).symm
    rw [LinearMap.add_apply, LinearMap.id_apply, hI, ← T1'_I, hN', add_zero]
  have eR : ∀ x y, dotB B ((LinearMap.id + N : W →ₗ[ℂ] W) (T1 lam γ μ ε k r x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (T1 lam γ μ ε k r y)) =
      dotB B (T1 lam γ μ ε k r x) (T1 lam γ μ ε k r y) := by
    intro x y; simp only [dotB_apply, LinearMap.add_apply, LinearMap.id_apply]
    exact dotB_add_I B _ _ _ _ (hN _) (hN _)
  simp only [eL, eR]

/-- Theorem thm:TPQAut (B) for the general form, `Θ` of type (T2). -/
theorem TPQAut_B_full (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hl : lam ≠ 0) (B : ℤ →₀ ℂ) (N N' : W →ₗ[ℂ] W) (hN : ∀ x, DI (N x) = N x) (hN' : ∀ x, N' (DI x) = 0) :
    (∀ x y, (LinearMap.id + N' : W →ₗ[ℂ] W) (T2' lam γ μ ε k e (dotB B x y)) =
        dotB B ((LinearMap.id + N : W →ₗ[ℂ] W) (T2 a lam γ μ ε k e g x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (T2 a lam γ μ ε k e g y))) ↔
      sig ε (e - k) γ (ε * μ) (eta B) = lam • eta B := by
  rw [← TPQAut_B a lam γ μ ε k e g hε hγ hl B]
  have eL : ∀ x y, (LinearMap.id + N' : W →ₗ[ℂ] W) (T2' lam γ μ ε k e (dotB B x y)) = T2' lam γ μ ε k e (dotB B x y) := by
    intro x y
    have hI : dotB B x y = DI (dotB B x y) := (dotB_in_I B x y).symm
    rw [LinearMap.add_apply, LinearMap.id_apply, hI, ← T2'_I, hN', add_zero]
  have eR : ∀ x y, dotB B ((LinearMap.id + N : W →ₗ[ℂ] W) (T2 a lam γ μ ε k e g x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (T2 a lam γ μ ε k e g y)) =
      dotB B (T2 a lam γ μ ε k e g x) (T2 a lam γ μ ε k e g y) := by
    intro x y; simp only [dotB_apply, LinearMap.add_apply, LinearMap.id_apply]
    exact dotB_add_I B _ _ _ _ (hN _) (hN _)
  simp only [eL, eR]

/-- Theorem thm:TPQAut (C) for the general form `(𝖠,F) = ((id+N')Θ' + Φ', (id+N)Θ + Φ)`,
`Θ` of type (T3), where `N`, `Φ` take values in `I`, `N'` vanishes on `I`, and `Φ'` vanishes on
`img(D_a)`. -/
theorem TPQAut_C_full (a lam γ μ : ℂ) (ε k e : ℤ) (g : ℤ → ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hl : lam ≠ 0) (hg : ∀ m : ℤ, g m * ((m:ℂ) + a) = 1) (B : ℤ →₀ ℂ) (N N' Φ Φ' : W →ₗ[ℂ] W)
    (hN : ∀ x, DI (N x) = N x) (hN' : ∀ x, N' (DI x) = 0) (hΦ : ∀ x, DI (Φ x) = Φ x)
    (hΦ' : ∀ z, Φ' (Da a z) = 0) :
    (∀ x y, (((LinearMap.id + N' : W →ₗ[ℂ] W) ∘ₗ T3' a lam γ μ ε k e g + Φ' : W →ₗ[ℂ] W)) (starB a B x y) =
        starB a B ((((LinearMap.id + N : W →ₗ[ℂ] W) ∘ₗ T3 γ μ lam ε k e + Φ : W →ₗ[ℂ] W)) x)
          ((((LinearMap.id + N : W →ₗ[ℂ] W) ∘ₗ T3 γ μ lam ε k e + Φ : W →ₗ[ℂ] W)) y)) ↔
      sig ε (e - k) γ (ε * μ) (eta B) = lam • eta B := by
  rw [← TPQAut_C a lam γ μ ε k e g hε hγ hl hg B]
  have eL : ∀ x y, (((LinearMap.id + N' : W →ₗ[ℂ] W) ∘ₗ T3' a lam γ μ ε k e g + Φ' : W →ₗ[ℂ] W)) (starB a B x y) =
      T3' a lam γ μ ε k e g (starB a B x y) := by
    intro x y
    have hI : starB a B x y = DI (starB a B x y) := by rw [starB_apply, DI_Da]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [starB_apply, hΦ', add_zero, ← starB_apply, hI, ← T3'_I, hN', add_zero]
  have eR : ∀ x y, starB a B ((((LinearMap.id + N : W →ₗ[ℂ] W) ∘ₗ T3 γ μ lam ε k e + Φ : W →ₗ[ℂ] W)) x)
      ((((LinearMap.id + N : W →ₗ[ℂ] W) ∘ₗ T3 γ μ lam ε k e + Φ : W →ₗ[ℂ] W)) y) =
      starB a B (T3 γ μ lam ε k e x) (T3 γ μ lam ε k e y) := by
    intro x y
    simp only [starB_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, add_assoc]
    rw [dotB_add_I B _ _ _ _ (by rw [map_add, hN, hΦ]) (by rw [map_add, hN, hΦ])]
  simp only [eL, eR]

/-! ### Corollary cor:TPAut (B) -/

lemma sig_L0_L0 (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) :
    st (sig ε s γ μ (L 0)) (sig ε s γ μ (L 0)) = L 0 := by
  rcases hε with rfl | rfl <;> simp [L, sigB, stB]

lemma sig_L0_L1 (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) :
    st (sig ε s γ μ (L 0)) (sig ε s γ μ (L ε)) = (γ ^ ε) • L 1 := by
  rcases hε with rfl | rfl <;> simp [L, sigB, stB]

/-- Corollary cor:TPAut (B): `f = (id+N)σ_{ε,s,γ,μ}` (`N` with values in `I`, vanishing on `I`)
is an automorphism of `(W(a,1), ⋆_B)` iff `εμ t^s B(γt^ε) = B`, i.e. `εσ(Bη) = Bη`. -/
theorem TPAut_B (a : ℂ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hs : (s:ℂ) + a = ε * a) (B : ℤ →₀ ℂ) (N : W →ₗ[ℂ] W) (hN1 : ∀ x, N (DI x) = 0)
    (hN2 : ∀ x, DI (N x) = N x) :
    (∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (starB a B x y)) =
        starB a B ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y))) ↔
      (ε:ℂ) • sig ε s γ μ (eta B) = eta B := by
  have eL : ∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (starB a B x y)) =
      (ε:ℂ) • Da a (st (sig ε s γ μ (eta B)) (st (sig ε s γ μ x) (sig ε s γ μ y))) := by
    intro x y
    have hI : sig ε s γ μ (starB a B x y) = DI (sig ε s γ μ (starB a B x y)) := by
      rw [starB_apply, ← DI_Da a, sig_I]
    rw [LinearMap.add_apply, LinearMap.id_apply, hI, hN1, add_zero, ← hI, starB_apply,
      sigma_starB a ε s γ μ hε hγ hs]
  have eR : ∀ x y, starB a B ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y)) =
      Da a (st (eta B) (st (sig ε s γ μ x) (sig ε s γ μ y))) := by
    intro x y
    simp only [starB_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [dotB_add_I B _ _ _ _ (hN2 _) (hN2 _)]
  simp only [eL, eR]
  constructor
  · intro h
    set C := (ε:ℂ) • sig ε s γ μ (eta B) - eta B
    have hC : DI C = C := by simp only [C, map_sub, map_smul, sig_eta_I, DI_eta]
    have hZ : ∀ x y, Da a (st C (st (sig ε s γ μ x) (sig ε s γ μ y))) = 0 := by
      intro x y
      have := h x y
      simp only [C, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at this ⊢
      rw [this, sub_self]
    have h0 := hZ (L 0) (L 0)
    have h1 := hZ (L 0) (L ε)
    rw [sig_L0_L0 ε s γ μ hε] at h0
    rw [sig_L0_L1 ε s γ μ hε, map_smul, map_smul, smul_eq_zero] at h1
    have hC0 := I_zero_of_Da2 a C hC 0 h0 (by simpa using h1.resolve_left (zpow_ne_zero _ hγ))
    exact sub_eq_zero.1 hC0
  · intro h x y
    conv_rhs => rw [← h]
    simp only [map_smul, LinearMap.smul_apply]

/-! ### Theorem thm:TPQAut (D), explicit form -/

/-- `N = R_{Kη} + 𝔭₁(K₂) + N₀` with `ε_a ∘ N₀ = 0` -/
noncomputable def Ncirc (K K2 : ℤ →₀ ℂ) (N0 : W →ₗ[ℂ] W) : W →ₗ[ℂ] W := st (eta K) + P1 K2 + N0

lemma epsA_Ncirc_witt (A0 : ℤ) (K K2 : ℤ →₀ ℂ) (N0 : W →ₗ[ℂ] W) (hN0 : ∀ x, epsA A0 (N0 x) = 0)
    (j : ℤ) (c : ℂ) :
    epsA A0 (Ncirc K K2 N0 (witt (single j c))) = c * (K (-A0 - j) + (j:ℂ)^2 * K2 (-A0 - j)) := by
  simp only [Ncirc, P1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, DI_witt, sub_zero, epsA_add, hN0, add_zero, st_Iw, epsA_eta, Dfull_witt',
    DL_single, lmul_single_left]
  push_cast; ring

lemma epsA_Ncirc_eta (A0 : ℤ) (K K2 : ℤ →₀ ℂ) (N0 : W →ₗ[ℂ] W) (hN0 : ∀ x, epsA A0 (N0 x) = 0)
    (Q : ℤ →₀ ℂ) : epsA A0 (Ncirc K K2 N0 (eta Q)) = 0 := by
  simp only [Ncirc, P1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, DI_eta, sub_self, map_zero, epsA_add, hN0, add_zero, st_eta_eta, epsA_zero]

lemma T3_witt1 (γ μ lam : ℂ) (ε k e n : ℤ) :
    T3 γ μ lam ε k e (witt (single n 1)) = witt (single (ε * n + k) (lam * ε * γ ^ n)) := by
  simp [T3]
lemma T3_eta1 (γ μ lam : ℂ) (ε k e m : ℤ) :
    T3 γ μ lam ε k e (eta (single m 1)) = eta (single (ε * m + e) (μ * γ ^ m)) := by
  simp [T3]

lemma epsA_F_witt (A0 : ℤ) (γ μ lam : ℂ) (ε k e : ℤ) (K K2 : ℤ →₀ ℂ) (N0 : W →ₗ[ℂ] W)
    (hN0 : ∀ x, epsA A0 (N0 x) = 0) (n : ℤ) :
    epsA A0 (((LinearMap.id + Ncirc K K2 N0) ∘ₗ T3 γ μ lam ε k e) (witt (single n 1))) =
      lam * ε * γ ^ n * (K (-A0 - (ε * n + k)) + (((ε * n + k : ℤ)):ℂ)^2 * K2 (-A0 - (ε * n + k))) := by
  rw [LinearMap.comp_apply, T3_witt1, LinearMap.add_apply, LinearMap.id_apply, epsA_add, epsA_witt,
    zero_add, epsA_Ncirc_witt A0 K K2 N0 hN0]

lemma epsA_F_eta (A0 : ℤ) (γ μ lam : ℂ) (ε k e : ℤ) (K K2 : ℤ →₀ ℂ) (N0 : W →ₗ[ℂ] W)
    (hN0 : ∀ x, epsA A0 (N0 x) = 0) (m : ℤ) :
    epsA A0 (((LinearMap.id + Ncirc K K2 N0) ∘ₗ T3 γ μ lam ε k e) (eta (single m 1))) =
      (single (ε * m + e) (μ * γ ^ m)) (-A0) := by
  rw [LinearMap.comp_apply, T3_eta1, LinearMap.add_apply, LinearMap.id_apply, epsA_add, epsA_eta,
    epsA_Ncirc_eta A0 K K2 N0 hN0, add_zero]

/-- Theorem thm:TPQAut (D), explicit part: for `F = (id+N)Θ` (`Θ` of type (T3) with `k + e = s`,
`s = εa - a`), `ε_a ∘ F = κε_a` for some `κ` iff `k = 0` and `K = -D_a²(K₂)`; then `κ = μγ^{-a}`. -/
theorem TPQAut_D_eps (A0 : ℤ) (γ μ lam : ℂ) (ε k e : ℤ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hμ : μ ≠ 0) (hl : lam ≠ 0) (hs : k + e = ε * A0 - A0) (K K2 : ℤ →₀ ℂ) (N0 : W →ₗ[ℂ] W)
    (hN0 : ∀ x, epsA A0 (N0 x) = 0) :
    (∃ κ : ℂ, ∀ x, epsA A0 (((LinearMap.id + Ncirc K K2 N0) ∘ₗ T3 γ μ lam ε k e) x) = κ * epsA A0 x) ↔
      (k = 0 ∧ ∀ j, K j = -(((j:ℂ) + A0)^2) * K2 j) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεC : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  constructor
  · rintro ⟨κ, hκ⟩
    have hk : k = 0 := by
      have := hκ (eta (single (ε * (-A0 - e)) 1))
      rw [epsA_F_eta A0 γ μ lam ε k e K K2 N0 hN0, epsA_eta,
        show ε * (ε * (-A0 - e)) + e = -A0 by rw [← mul_assoc, hε2]; ring] at this
      simp only [single_eq_same] at this
      by_contra hk
      have hne : ¬ (ε * (-A0 - e) = -A0) := by rcases hε with rfl | rfl <;> omega
      rw [single_apply, if_neg hne, mul_zero] at this
      exact mul_ne_zero hμ (zpow_ne_zero _ hγ) this
    refine ⟨hk, fun j => ?_⟩
    subst hk
    have := hκ (witt (single (ε * (-A0 - j)) 1))
    rw [epsA_F_witt A0 γ μ lam ε 0 e K K2 N0 hN0, epsA_witt, mul_zero,
      show ε * (ε * (-A0 - j)) + 0 = -A0 - j by rw [← mul_assoc, hε2]; ring,
      show -A0 - (-A0 - j) = j by ring] at this
    have h3 := (mul_eq_zero.1 this).resolve_left
      (mul_ne_zero (mul_ne_zero hl hεC) (zpow_ne_zero _ hγ))
    push_cast at h3; linear_combination h3
  · rintro ⟨rfl, hK⟩
    refine ⟨μ * γ ^ (-A0), fun x => ?_⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, epsA_add, epsA_add, hf, hg]; ring
    | single i c =>
      obtain ⟨_|_, n⟩ := i
      · have e1 : single (false, n) c = c • witt (single n 1) := by simp
        rw [e1, map_smul, epsA_smul, epsA_smul, epsA_F_witt A0 γ μ lam ε 0 e K K2 N0 hN0, epsA_witt,
          hK]
        push_cast; ring
      · have e1 : single (true, n) c = c • eta (single n 1) := by simp
        rw [e1, map_smul, epsA_smul, epsA_smul, epsA_F_eta A0 γ μ lam ε 0 e K K2 N0 hN0, epsA_eta]
        by_cases hn : n = -A0
        · subst hn
          rw [show ε * -A0 + e = -A0 by rcases hε with rfl | rfl <;> omega]; simp; ring
        · have h' : ε * n + e ≠ -A0 := by rcases hε with rfl | rfl <;> omega
          simp [single_apply, h', Ne.symm h', hn, Ne.symm hn]

/-- Theorem thm:TPQAut (D): `(𝖠,F)` with `F = (id+N)Θ` is a quasi-automorphism of `(W(a,1), ∘_w)`
(`a = A0 ∈ ℤ`, `w ≠ 0`) iff `k = 0`, `K = -D_a²(K₂)`, and `𝖠(w) = (μγ^{-a})²w`. -/
theorem TPQAut_D (A0 : ℤ) (γ μ lam : ℂ) (ε k e : ℤ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hμ : μ ≠ 0) (hl : lam ≠ 0) (hs : k + e = ε * A0 - A0) (K K2 : ℤ →₀ ℂ) (N0 : W →ₗ[ℂ] W)
    (hN0 : ∀ x, epsA A0 (N0 x) = 0) (w : W) (hw : w ≠ 0) (Aq : W →ₗ[ℂ] W) :
    (∀ x y, Aq (circ A0 w x y) = circ A0 w (((LinearMap.id + Ncirc K K2 N0) ∘ₗ T3 γ μ lam ε k e) x)
        (((LinearMap.id + Ncirc K K2 N0) ∘ₗ T3 γ μ lam ε k e) y)) ↔
      (k = 0 ∧ (∀ j, K j = -(((j:ℂ) + A0)^2) * K2 j) ∧ Aq w = ((μ * γ ^ (-A0)) ^ 2) • w) := by
  set F := (LinearMap.id + Ncirc K K2 N0) ∘ₗ T3 γ μ lam ε k e
  have hε' : ∃ x0, (Finsupp.lapply (true, -A0) : W →ₗ[ℂ] ℂ) x0 ≠ 0 := ⟨single (true, -A0) 1, by simp⟩
  have base := circ_qaut_iff (Finsupp.lapply (true, -A0)) hε' w hw Aq F
  simp only [Finsupp.lapply_apply] at base
  simp only [circ_apply, epsA]
  rw [base]
  have ex := TPQAut_D_eps A0 γ μ lam ε k e hε hγ hμ hl hs K K2 N0 hN0
  simp only [epsA] at ex
  have κval : k = 0 → ∀ κ : ℂ, (∀ x, (F x) (true, -A0) = κ * x (true, -A0)) → κ = μ * γ ^ (-A0) := by
    intro hk κ hκ
    have := hκ (eta (single (-A0) 1))
    have h2 := epsA_F_eta A0 γ μ lam ε k e K K2 N0 hN0 (-A0)
    simp only [epsA] at h2
    rw [h2, show ε * -A0 + e = -A0 by subst hk; rcases hε with rfl | rfl <;> omega] at this
    simp [eta_apply_true] at this; rw [zpow_neg]; exact this.symm
  constructor
  · rintro ⟨κ, hκ, hA⟩
    obtain ⟨hk, hK⟩ := ex.1 ⟨κ, hκ⟩
    exact ⟨hk, hK, by rw [hA, κval hk κ hκ]⟩
  · rintro ⟨hk, hK, hA⟩
    obtain ⟨κ, hκ⟩ := ex.2 ⟨hk, hK⟩
    exact ⟨κ, hκ, by rw [hA, κval hk κ hκ]⟩

end Wab
