/-
  PART 9: the remaining examples and remarks.
  * Example ex:SB (1)–(3);
  * the Example after Theorem thm:aut-classes (automorphisms of `(W,·_{t^j})`, finiteness of `Stab(B_{p,β})`);
  * the Remark after Corollary cor:TPAut (`σR_w = R_{w'}σ`, uniqueness of `F = R_w∘f`).
-/
import WabLean.P9Circ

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

/-! ### Example ex:SB -/

/-- powers `X^n` for the product of Laurent polynomials -/
noncomputable def powL (X : ℤ →₀ ℂ) : ℕ → (ℤ →₀ ℂ)
  | 0 => single 0 1
  | n + 1 => lmul X (powL X n)

lemma DL0_lmul (R X : ℤ →₀ ℂ) : DL 0 (lmul R X) = lmul (DL 0 R) X + lmul R (DL 0 X) := by
  have := DL_lmul 0 0 R X; rwa [add_zero] at this

/-- `D_0(X^{n+1}) = (n+1)D_0(X)X^n` -/
lemma DL0_powL (X : ℤ →₀ ℂ) (n : ℕ) :
    DL 0 (powL X (n + 1)) = ((n + 1 : ℕ) : ℂ) • lmul (DL 0 X) (powL X n) := by
  induction n with
  | zero =>
    show DL 0 (lmul X (single 0 1)) = ((0 + 1 : ℕ) : ℂ) • lmul (DL 0 X) (single 0 1)
    rw [lmul_comm X, lmul_one_left, lmul_comm, lmul_one_left]; simp
  | succ n ih =>
    have e : lmul X (lmul (DL 0 X) (powL X n)) = lmul (DL 0 X) (powL X (n + 1)) := by
      rw [show powL X (n + 1) = lmul X (powL X n) from rfl, ← lmul_assoc, ← lmul_assoc, lmul_comm X]
    rw [show powL X (n + 1 + 1) = lmul X (powL X (n + 1)) from rfl, DL0_lmul, ih, lmul_smul_right, e]
    rw [show ((n + 1 + 1 : ℕ) : ℂ) = 1 + ((n + 1 : ℕ) : ℂ) by push_cast; ring, add_smul, one_smul]

/-- `D_a(t^{-a}G) = t^{-a}D_0(G)` for `a = -n₀ ∈ ℤ`. -/
lemma DL_tshift (a : ℂ) (n0 : ℤ) (hn0 : (n0:ℂ) + a = 0) (G : ℤ →₀ ℂ) :
    DL a (lmul (single n0 1) G) = lmul (single n0 1) (DL 0 G) := by
  have := DL_lmul a 0 (single n0 1) G
  rw [add_zero, DL_single, hn0, zero_mul, single_zero, lmul_zero_left, zero_add] at this
  exact this

lemma twoPt_X (ρ : ℂ) (hρ : ρ ≠ 0) : TwoPt (single 1 1 - single 0 ρ : ℤ →₀ ℂ) :=
  ⟨0, 1, by norm_num, by simp [hρ], by simp⟩

lemma powL_ne_zero (X : ℤ →₀ ℂ) (hX : X ≠ 0) (n : ℕ) : powL X n ≠ 0 := by
  induction n with
  | zero => simp [powL]
  | succ n ih => exact lmul_ne_zero _ _ hX ih

lemma twoPt_powL (X : ℤ →₀ ℂ) (hX : TwoPt X) (n : ℕ) : TwoPt (powL X (n + 1)) := by
  rw [powL, lmul_comm]; exact twoPt_lmul _ _ (powL_ne_zero X hX.ne_zero n) hX

lemma DL0_X (ρ : ℂ) : DL 0 (single 1 1 - single 0 ρ : ℤ →₀ ℂ) = single 1 1 := by
  rw [map_sub, DL_single, DL_single]; simp

lemma lmul_ss (i j : ℤ) (Y : ℤ →₀ ℂ) : lmul (single i 1) (lmul (single j 1) Y) = lmul (single (i + j) 1) Y := by
  rw [← lmul_assoc, lmul_single_single, one_mul]

/-- `S_B = ℂ(p,1)` as soon as `(p,1) ∈ S_B` and `wid(B) ≥ 1` (Theorem thm:der-classes (B)(ii)). -/
lemma SB_line (a : ℂ) (B p : ℤ →₀ ℂ) (hB : TwoPt B) (hp : DL a (lmul p B) = B) (q : ℤ →₀ ℂ) (ν : ℂ) :
    DL a (lmul q B) = ν • B ↔ q = ν • p := by
  constructor
  · intro hq
    exact der_classes_Bii_inj a B hB q (ν • p) ν hq (by rw [lmul_smul_left, map_smul, hp])
  · rintro rfl; rw [lmul_smul_left, map_smul, hp]

/-- Example ex:SB (1): `a = -n₀ ∈ ℤ`, `r ≥ 2`, `ρ ≠ 0`, `B = t^{1-a}(t-ρ)^{r-1}`:
`S_B = ℂ((t-ρ)/(rt), 1)`. -/
theorem exSB_1 (a : ℂ) (n0 : ℤ) (hn0 : (n0:ℂ) + a = 0) (r : ℕ) (hr : 2 ≤ r) (ρ : ℂ) (hρ : ρ ≠ 0) :
    let X : ℤ →₀ ℂ := single 1 1 - single 0 ρ
    let B := lmul (single (n0 + 1) 1) (powL X (r - 1))
    let p := ((r:ℂ)⁻¹) • lmul (single (-1) 1) X
    DL a (lmul p B) = B ∧ ∀ (q : ℤ →₀ ℂ) (ν : ℂ), DL a (lmul q B) = ν • B ↔ q = ν • p := by
  intro X B p
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  have hB : TwoPt B := twoPt_lmul _ _ (by simp) (by
    rw [show n + 2 - 1 = n + 1 by omega]; exact twoPt_powL X (twoPt_X ρ hρ) n)
  have key : DL a (lmul p B) = B := by
    have e1 : lmul p B = ((n + 2 : ℕ) : ℂ)⁻¹ • lmul (single n0 1) (powL X (n + 2)) := by
      simp only [p, B, lmul_smul_left]
      congr 1
      rw [show n + 2 - 1 = n + 1 by omega, show powL X (n + 2) = lmul X (powL X (n + 1)) from rfl,
        lmul_assoc, lmul_left_comm X, ← lmul_assoc (single (-1) 1), lmul_single_single, one_mul,
        show -1 + (n0 + 1) = n0 by ring]
    rw [e1, map_smul, DL_tshift a n0 hn0, DL0_powL, DL0_X, lmul_smul_right, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (show n + 2 ≠ 0 by omega)), one_smul, ← lmul_assoc,
      lmul_single_single, one_mul]
    simp only [B]; rw [show n + 2 - 1 = n + 1 by omega]
  exact ⟨key, SB_line a B p hB key⟩

/-- the computation behind Example ex:SB (2): if `D_0(XP) = m t P` with `X = t - ρ`, then
`D_a(((mρ)^{-1}X) · t^{n₀-m}P) = t^{n₀-m}P`. -/
lemma exSB_2_core (a : ℂ) (n0 : ℤ) (hn0 : (n0:ℂ) + a = 0) (m : ℤ) (hm0 : (m:ℂ) ≠ 0) (ρ : ℂ) (hρ : ρ ≠ 0)
    (X P : ℤ →₀ ℂ) (hX : X = single 1 1 - single 0 ρ) (hXP : DL 0 (lmul X P) = (m:ℂ) • lmul (single 1 1) P) :
    DL a (lmul (((m:ℂ) * ρ)⁻¹ • X) (lmul (single (n0 - m) 1) P)) = lmul (single (n0 - m) 1) P := by
  have hBdef : lmul (single (n0 - m) 1) P = lmul (single n0 1) (lmul (single (-m) 1) P) := by
    rw [lmul_ss, show n0 + -m = n0 - m by ring]
  have hs : DL 0 (single (-m) (1:ℂ)) = (-(m:ℂ)) • single (-m) 1 := by
    rw [DL_single, smul_single, smul_eq_mul]; congr 1; push_cast; ring
  have hX' : lmul (single (-m) 1) (lmul (single 1 1) P) - lmul (single (-m) 1) (lmul X P) =
      ρ • lmul (single (-m) 1) P := by
    rw [← lmul_sub_right, ← lmul_sub_left, hX, sub_sub_cancel,
      show (single 0 ρ : ℤ →₀ ℂ) = ρ • single 0 1 by simp, lmul_smul_left, lmul_one_left, lmul_smul_right]
  have hD : DL 0 (lmul (single (-m) 1) (lmul X P)) = ((m:ℂ) * ρ) • lmul (single (-m) 1) P := by
    rw [DL0_lmul, hs, hXP, lmul_smul_left, lmul_smul_right, mul_smul, ← hX', smul_sub, neg_smul]
    abel
  rw [hBdef, lmul_smul_left, lmul_left_comm X, lmul_left_comm X, map_smul, DL_tshift a n0 hn0, hD,
    lmul_smul_right, smul_smul, inv_mul_cancel₀ (mul_ne_zero hm0 hρ), one_smul]

/-- Example ex:SB (2): `a = -n₀ ∈ ℤ`, `r ≥ 2`, `ρ ≠ 0`, `B = t^{-a-r}(t-ρ)^{r-1}`:
`S_B = ℂ((t-ρ)/(rρ), 1)`. -/
theorem exSB_2 (a : ℂ) (n0 : ℤ) (hn0 : (n0:ℂ) + a = 0) (n : ℕ) (ρ : ℂ) (hρ : ρ ≠ 0) :
    DL a (lmul (((((n + 2 : ℕ) : ℤ) : ℂ) * ρ)⁻¹ • (single 1 1 - single 0 ρ))
        (lmul (single (n0 - ((n + 2 : ℕ) : ℤ)) 1) (powL (single 1 1 - single 0 ρ) (n + 1)))) =
      lmul (single (n0 - ((n + 2 : ℕ) : ℤ)) 1) (powL (single 1 1 - single 0 ρ) (n + 1)) ∧
    ∀ (q : ℤ →₀ ℂ) (ν : ℂ), DL a (lmul q (lmul (single (n0 - ((n + 2 : ℕ) : ℤ)) 1)
        (powL (single 1 1 - single 0 ρ) (n + 1)))) =
        ν • lmul (single (n0 - ((n + 2 : ℕ) : ℤ)) 1) (powL (single 1 1 - single 0 ρ) (n + 1)) ↔
      q = ν • (((((n + 2 : ℕ) : ℤ) : ℂ) * ρ)⁻¹ • (single 1 1 - single 0 ρ)) := by
  have hm0 : ((((n + 2 : ℕ) : ℤ)) : ℂ) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  have hXP : DL 0 (lmul (single 1 1 - single 0 ρ) (powL (single 1 1 - single 0 ρ) (n + 1))) =
      ((((n + 2 : ℕ) : ℤ)) : ℂ) • lmul (single 1 1) (powL (single 1 1 - single 0 ρ) (n + 1)) := by
    have := DL0_powL (single 1 1 - single 0 ρ) (n + 1)
    rw [DL0_X] at this
    rw [show ((((n + 2 : ℕ) : ℤ)) : ℂ) = ((n + 1 + 1 : ℕ) : ℂ) by push_cast; ring, ← this]; rfl
  have key := exSB_2_core a n0 hn0 _ hm0 ρ hρ _ _ rfl hXP
  refine ⟨key, SB_line a _ _ ?_ key⟩
  exact twoPt_lmul _ _ (by simp) (twoPt_powL _ (twoPt_X ρ hρ) n)

/-- Example ex:SB (3): `a = -2`, `B = 1 + t`: `p_B = -(1+t)/2`, and `ad(-(L_0+L_1)/2) + D_I` is a
derivation of `W_{(0,1+t)}(-2,-1)` which is not of the form `ad(kη)`. -/
theorem exSB_3 :
    let B : ℤ →₀ ℂ := single 0 1 + single 1 1
    let p : ℤ →₀ ℂ := (-(1:ℂ) / 2) • B
    DL (-2) (lmul p B) = B ∧
    (∀ x y, (br (-2) (-1) (witt p + eta 0) + (1:ℂ) • DI) (dotU (witt 0 + eta B) x y) =
        dotU (witt 0 + eta B) ((br (-2) (-1) (witt p + eta 0) + (1:ℂ) • DI) x) y +
          dotU (witt 0 + eta B) x ((br (-2) (-1) (witt p + eta 0) + (1:ℂ) • DI) y)) ∧
    ¬ ∃ k : ℤ →₀ ℂ, ∀ x, (br (-2) (-1) (witt p + eta 0) + (1:ℂ) • DI) x = br (-2) (-1) (eta k) x := by
  intro B p
  have key : DL (-2) (lmul p B) = B := by
    simp only [p, B, lmul_smul_left, lmul_add_left, lmul_add_right, lmul_single_single, map_smul, map_add,
      DL_single]
    ext N; simp only [Finsupp.smul_apply, Finsupp.add_apply, single_apply, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring) | simp_all <;> omega
  refine ⟨key, (der_u_iff (-2) 1 p 0 0 B).2 ⟨by simp [lmul_zero_right], by
    rw [lmul_zero_left, add_zero, one_smul, key]⟩, ?_⟩
  rintro ⟨k, hk⟩
  have := congrArg (fun z : W => z (false, 1)) (hk (L 0))
  rw [br_eta_false] at this
  simp [p, B, L, witt, brB, DI, Finsupp.mapDomain_add, Finsupp.mapDomain_single, single_apply] at this

/-! ### The Example after Theorem thm:aut-classes -/

/-- the Example after Theorem thm:aut-classes: for `B = t^j` and `f = (id+N)σ_{ε,s,γ,μ}`, `f` is an
automorphism of `(W,·_{t^j})` iff `(ε,s,μ) = (1,0,γ^{-j})`, or `j = -a` and `(ε,s,μ) = (-1,-2a,γ^{a})`. -/
theorem ex_aut_tj (a : ℂ) (j : ℤ) (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0)
    (hs : (s:ℂ) + a = ε * a) (N : W →ₗ[ℂ] W) (hN1 : ∀ x, N (DI x) = 0) (hN2 : ∀ x, DI (N x) = N x) :
    (∀ x y, (LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ (dotB (single j 1) x y)) =
        dotB (single j 1) ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ x)) ((LinearMap.id + N : W →ₗ[ℂ] W) (sig ε s γ μ y))) ↔
      ((ε = 1 ∧ s = 0 ∧ μ = γ ^ (-j)) ∨ (ε = -1 ∧ (j:ℂ) = -a ∧ s = 2 * j ∧ μ = γ ^ (-j))) := by
  rw [iso_B ε s γ μ hε hγ (single j 1) (single j 1) N hN1 hN2, sig_eta]
  constructor
  · intro h
    have h' := eta_injective h
    rw [phiE_single, smul_single, shiftL_single, Finsupp.single_eq_single_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have hμ : μ = γ ^ (-j) := by
        rw [zpow_neg]; rw [smul_eq_mul, one_mul] at h2
        exact eq_inv_of_mul_eq_one_left h2
      rcases admP_cases a ε s hε hs with ⟨rfl, rfl⟩ | ⟨rfl, hs'⟩
      · exact Or.inl ⟨rfl, rfl, hμ⟩
      · refine Or.inr ⟨rfl, ?_, by omega, hμ⟩
        have : s = 2 * j := by omega
        have h3 : (s:ℂ) = 2 * j := by rw [this]; push_cast; ring
        rw [hs'] at h3; linear_combination -h3 / 2
    · exact absurd h2 one_ne_zero
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, hj, rfl, rfl⟩)
    · rw [phiE_single, smul_single, shiftL_single, smul_eq_mul]
      congr 2
      · ring
      · rw [one_mul, ← zpow_add₀ hγ, neg_add_cancel, zpow_zero]
    · rw [phiE_single, smul_single, shiftL_single, smul_eq_mul]
      congr 2
      · ring
      · rw [one_mul, ← zpow_add₀ hγ, neg_add_cancel, zpow_zero]

/-- the Example after Theorem thm:aut-classes, second part: for `B = B_{p,β}` of width `d ≥ 1` the
orientation-preserving stabilizer `{σ_{1,0,ζ,ζ^{-p}} : ζ ∈ U_d, ζ^iβ_i = β_i}` is finite. -/
theorem ex_aut_Bp_finite (p d : ℤ) (hd : 1 ≤ d) (B : ℤ →₀ ℂ) (hB : IsNF p d B) :
    Set.Finite {x : ℂ × ℂ | x.1 ≠ 0 ∧ x.2 • phiE 1 x.1 B = B} ∧
    ∀ γ μ : ℂ, γ ≠ 0 → (μ • phiE 1 γ B = B ↔ γ ^ d = 1 ∧ μ = γ ^ (-p) ∧ ∀ i, γ ^ i * B (p + i) = B (p + i)) := by
  obtain ⟨hs, hp1, hq1⟩ := hB
  have hBp : B p ≠ 0 := by rw [hp1]; exact one_ne_zero
  have char : ∀ γ μ : ℂ, γ ≠ 0 →
      (μ • phiE 1 γ B = B ↔ γ ^ d = 1 ∧ μ = γ ^ (-p) ∧ ∀ i, γ ^ i * B (p + i) = B (p + i)) := by
    intro γ μ hγ
    rw [stabB_iff γ μ hγ B p hBp]
    constructor
    · rintro ⟨hμ, h⟩
      have hd1 : γ ^ d = 1 := by
        have := h (p + d) (Finsupp.mem_support_iff.2 (by rw [hq1]; exact one_ne_zero))
        rwa [show p + d - p = d by ring] at this
      refine ⟨hd1, hμ, fun i => ?_⟩
      by_cases hi : B (p + i) = 0
      · rw [hi, mul_zero]
      · have := h (p + i) (Finsupp.mem_support_iff.2 hi)
        rw [show p + i - p = i by ring] at this; rw [this, one_mul]
    · rintro ⟨-, hμ, h⟩
      refine ⟨hμ, fun j hj => ?_⟩
      have := h (j - p)
      rw [show p + (j - p) = j by ring] at this
      exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hj) (by rw [one_mul]; exact this)
  refine ⟨?_, char⟩
  apply ((zpow_eq_finite d (by omega) 1).image (fun γ => (γ, γ ^ (-p)))).subset
  rintro ⟨γ, μ⟩ ⟨hγ, h⟩
  obtain ⟨h1, h2, -⟩ := (char γ μ hγ).1 h
  exact ⟨γ, h1, by simp [h2]⟩

/-! ### The Remark after Corollary cor:TPAut -/

/-- the Remark after Corollary cor:TPAut: `σ_{ε,s,γ,μ} ∘ R_w = R_{w'} ∘ σ_{ε,s,γ,μ}` with
`w' = εσ(w) = φ(w₁) + εμt^sφ(w₂)η`. -/
theorem rem_sig_Rw (ε s : ℤ) (γ μ : ℂ) (hε : ε = 1 ∨ ε = -1) (hγ : γ ≠ 0) (w x : W) :
    sig ε s γ μ (st w x) = st ((ε:ℂ) • sig ε s γ μ w) (sig ε s γ μ x) := by
  have h := sigma_dotU ε s γ μ hε hγ (L 0) w x
  simp only [dotU_apply, st_one] at h
  rw [h, sig_L0' ε s γ μ hε, map_smul, LinearMap.smul_apply, st_one, map_smul, LinearMap.smul_apply]

/-- the Remark after Corollary cor:TPAut, the key step: a multiplication operator `R_v` is an
automorphism of the Lie algebra `W(a,-1)` only for `v = 1`. -/
theorem rem_Rv_aut (a : ℂ) (AD : AutDescr a) (v : W) (h : IsAutW a (st v)) : v = L 0 := by
  obtain ⟨k, ε, s, γ, μ, hε, hγ, hs, he⟩ := AD (st v) h
  have app : ∀ x, st v x = Ek a k (sig ε s γ μ x) := fun x => by rw [he]; rfl
  have hv : v = (ε:ℂ) • Ek a k (L 0) := by
    have := app (L 0); rw [st_comm, st_one, sig_L0' ε s γ μ hε, map_smul] at this; exact this
  have hL0 : L 0 = witt (single 0 1) := by simp [L, witt]
  have hvw : wpL v = (ε:ℂ) • single 0 1 := by
    rw [hv, map_smul, hL0, Ek_witt, map_add, wpL_witt, wpL_eta, add_zero]
  have stI : ∀ Q, st v (eta Q) = eta (lmul ((ε:ℂ) • single 0 1) Q) := by
    intro Q
    conv_lhs => rw [decompL v]
    rw [map_add, LinearMap.add_apply, st_wI, st_eta_eta, add_zero, hvw]
  -- comparing `I_0` and `I_1`
  have hεne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have c0 := app (eta (single 0 1))
  rw [stI, sig_eta, Ek_eta, phiE_single] at c0
  simp only [smul_single, shiftL_single, lmul_single_single, smul_eq_mul, mul_zero, zero_add, add_zero,
    mul_one, one_mul, zpow_zero] at c0
  have e0 := eta_injective c0
  rw [Finsupp.single_eq_single_iff] at e0
  obtain ⟨hs0, hμ⟩ : s = 0 ∧ μ = ε := by
    rcases e0 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨by omega, by first | exact h2.symm | exact h2⟩
    · exact absurd h1 hεne
  subst hs0; subst hμ
  have c1 := app (eta (single 1 1))
  rw [stI, sig_eta, Ek_eta, phiE_single] at c1
  simp only [smul_single, shiftL_single, lmul_single_single, smul_eq_mul, mul_zero, zero_add, add_zero,
    mul_one, one_mul, zpow_one] at c1
  have e1 := eta_injective c1
  rw [Finsupp.single_eq_single_iff] at e1
  obtain ⟨hε1, hγ1⟩ : ε = 1 ∧ γ = 1 := by
    rcases e1 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have : ε = 1 := by omega
      subst this; refine ⟨rfl, ?_⟩; simpa using h2.symm
    · exact absurd h1 hεne
  subst hε1; subst hγ1
  have app' : ∀ x, st v x = Ek a k x := fun x => by rw [app, Int.cast_one, sig_id]
  -- comparing `L_1`
  have hv' : v = L 0 + eta (DL a k) := by
    rw [hv, Int.cast_one, one_smul, hL0, Ek_witt, DL_def]
  have c2 := app' (witt (single 1 1))
  rw [hv', map_add, LinearMap.add_apply, st_one, st_Iw, Ek_witt] at c2
  have c3 := (witt_eta_inj c2).2
  have hk : k = 0 := by
    ext N
    have := DFunLike.congr_fun c3 (N + 1)
    rw [lmul_single_left, MopB_coef, Finsupp.sum_single_index (by simp), DL_apply] at this
    simp only [one_mul, show N + 1 - 1 = N by ring] at this
    push_cast at this
    have : k N = 0 := by linear_combination this
    simpa using this
  rw [hv', hk, map_zero, map_zero, add_zero]

/-- the Remark after Corollary cor:TPAut: the decomposition `F = R_w ∘ f` (`w` invertible,
`f ∈ Aut W(a,-1)`) is unique. -/
theorem rem_Rw_unique (a : ℂ) (AD : AutDescr a) (w w' w1' : W) (hw' : st w' w1' = L 0)
    (f f' : W →ₗ[ℂ] W) (hf : IsAutW a f) (hf' : IsAutW a f') (h : ∀ x, st w (f x) = st w' (f' x)) :
    w = w' ∧ f = f' := by
  obtain ⟨g, hg, hgf, hfg⟩ := isAutB_inv a (-1) f hf
  set v := st w1' w
  have hv : ∀ y, st v y = f' (g y) := by
    intro y
    have h1 := h (g y); rw [hfg] at h1
    calc st v y = st w1' (st w y) := by rw [st_assoc]
      _ = st w1' (st w' (f' (g y))) := by rw [h1]
      _ = f' (g y) := by rw [← st_assoc, st_comm w1' w', hw', st_one]
  have hvaut : IsAutW a (st v) := by
    have : st v = f' ∘ₗ g := LinearMap.ext hv
    rw [this]; exact isAutW_comp a _ _ hf' hg
  have hv1 := rem_Rv_aut a AD v hvaut
  have hff : f = f' := by
    refine LinearMap.ext fun x => ?_
    have := hv (f x); rw [hv1, st_one, hgf] at this; exact this
  refine ⟨?_, hff⟩
  have : w = st w' v := by rw [← st_assoc, hw', st_one]
  rw [this, hv1, st_comm, st_one]

end Wab
