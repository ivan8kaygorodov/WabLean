/-
  PART 4, §4 (remaining parts).
  * Proposition prop:SB (B): `c[p,q] = νq - ν'p`; the kernel of `(p,ν) ↦ ν` on `S_B^{(c)}` has
    dimension `≤ 1`; `rank S_B^{(c)} ≤ 2`.  (C): `c = 0`, `B` non-monomial.
  * Theorem thm:der-classes (B)(ii), (C), (D).
  * Theorem thm:TPQDer (C), explicit form; Corollary cor:TPdelta (A)(iii).
-/
import WabLean.P4Laurent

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

/-! ### Translation to Laurent polynomials -/

lemma DL_def (c : ℂ) (Y : ℤ →₀ ℂ) : MopB c (single 0 1) Y = DL c Y := rfl

lemma Da_eta' (a : ℂ) (Y : ℤ →₀ ℂ) : Da a (eta Y) = eta (DL a Y) := Da_eta a Y
lemma Dfull_witt' (a : ℂ) (Y : ℤ →₀ ℂ) : Dfull a (witt Y) = witt (DL 0 Y) := Dfull_witt a Y
lemma Dfull_eta' (a : ℂ) (Y : ℤ →₀ ℂ) : Dfull a (eta Y) = eta (DL a Y) := Dfull_eta a Y

/-- right multiplication as a linear map -/
noncomputable def lmulR (R : ℤ →₀ ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := wpL ∘ₗ st.flip (witt R) ∘ₗ witt

lemma lmulR_apply (R X : ℤ →₀ ℂ) : lmulR R X = lmul X R := rfl

attribute [local irreducible] lmul DL

lemma witt_eta_inj {X Y X' Y' : ℤ →₀ ℂ} (h : witt X + eta Y = witt X' + eta Y') : X = X' ∧ Y = Y' := by
  constructor
  · ext N; have := congrArg (fun z : W => z (false, N)) h
    simpa [witt_apply_false, eta_apply_false] using this
  · ext N; have := congrArg (fun z : W => z (true, N)) h
    simpa [witt_apply_true, eta_apply_true] using this

/-- the Laurent form of `L_c(p,ν) = pD_a(B) + cD_0(p)B - νB` -/
noncomputable def LcL (a c ν : ℂ) (p B : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  lmul p (DL a B) + c • lmul (DL 0 p) B - ν • B

lemma Lc_eq (a c ν : ℂ) (p B : ℤ →₀ ℂ) : Lc a c ν p B = eta (LcL a c ν p B) := by
  simp only [Lc, LcL, Da_eta', Dfull_witt', st_wI, map_add, map_sub, map_smul]

/-- `[p,q] = D_0(p)q - pD_0(q)` -/
noncomputable def brk (p q : ℤ →₀ ℂ) : ℤ →₀ ℂ := lmul (DL 0 p) q - lmul p (DL 0 q)

lemma DL_supp (c : ℂ) (Y : ℤ →₀ ℂ) (j : ℤ) (h : DL c Y j ≠ 0) : Y j ≠ 0 := by
  rw [DL_apply] at h; exact right_ne_zero_of_mul h

/-- `[p,q] = 0` and `q ≠ 0` imply `p ∈ ℂq`. -/
theorem brk_zero (p q : ℤ →₀ ℂ) (hq : q ≠ 0) (h : brk p q = 0) : ∃ l : ℂ, p = l • q := by
  obtain ⟨hqn, hqs⟩ := dtop_spec q hq
  refine ⟨p (dtop q) / q (dtop q), ?_⟩
  have hrq : brk (p - (p (dtop q) / q (dtop q)) • q) q = 0 := by
    have e : brk (p - (p (dtop q) / q (dtop q)) • q) q =
        brk p q - (p (dtop q) / q (dtop q)) • (lmul (DL 0 q) q - lmul q (DL 0 q)) := by
      simp only [brk, lmul_sub_left, map_sub, map_smul, lmul_smul_left, smul_sub]; abel
    rw [e, h, lmul_comm (DL 0 q) q, sub_self, smul_zero, sub_zero]
  by_contra hne
  have hr : p - (p (dtop q) / q (dtop q)) • q ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0)
  generalize hR : p - (p (dtop q) / q (dtop q)) • q = r at hr hrq
  obtain ⟨hrt, hrs⟩ := dtop_spec r hr
  have t1 := lmul_top_le (DL 0 r) q (dtop r) (dtop q) (fun j hj => hrs j (DL_supp 0 r j hj)) hqs
  have t2 := lmul_top_le r (DL 0 q) (dtop r) (dtop q) hrs (fun j hj => hqs j (DL_supp 0 q j hj))
  have := congrArg (fun Y : ℤ →₀ ℂ => Y (dtop r + dtop q)) hrq
  simp only [brk, Finsupp.sub_apply, t1.1, t2.1, DL_apply, Finsupp.zero_apply] at this
  have e : ((dtop r : ℂ) - dtop q) * (r (dtop r) * q (dtop q)) = 0 := by linear_combination this
  have hdeg : dtop r = dtop q := by
    have := (mul_eq_zero.1 e).resolve_right (mul_ne_zero hrt hqn)
    exact_mod_cast sub_eq_zero.1 this
  apply hrt; rw [hdeg, ← hR]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  field_simp; ring

/-! ### Proposition prop:SB (B) -/

/-- Proposition prop:SB (B), second part: `c[p,q] = νq - ν'p` for `(p,ν),(q,ν') ∈ S_B^{(c)}`. -/
theorem SB_B_bracket (a c ν ν' : ℂ) (p q B : ℤ →₀ ℂ) (hB : B ≠ 0)
    (h1 : LcL a c ν p B = 0) (h2 : LcL a c ν' q B = 0) : c • brk p q = ν • q - ν' • p := by
  have h := SB_identity a c ν ν' p q B
  rw [Lc_eq, Lc_eq, h1, h2, map_zero, map_zero, map_zero, sub_zero] at h
  simp only [Dfull_witt', st_ww, ← map_smul, ← map_sub, ← map_add, st_wI] at h
  have h' : lmul (c • (lmul (DL 0 p) q - lmul p (DL 0 q)) - ν • q + ν' • p) B = 0 :=
    eta_injective (by rw [← h, map_zero])
  rcases (lmul_eq_zero_iff _ _).1 h' with h'' | h''
  · rw [brk]; linear_combination (norm := module) h''
  · exact absurd h'' hB

/-- Proposition prop:SB (B): for `c ≠ 0` the elements `(p,0)` of `S_B^{(c)}` form a space of
dimension `≤ 1`. -/
theorem SB_B_ker (a c : ℂ) (hc : c ≠ 0) (p q B : ℤ →₀ ℂ) (hB : B ≠ 0) (hq : q ≠ 0)
    (h1 : LcL a c 0 p B = 0) (h2 : LcL a c 0 q B = 0) : ∃ l : ℂ, p = l • q := by
  have := SB_B_bracket a c 0 0 p q B hB h1 h2
  simp only [zero_smul, sub_zero, smul_eq_zero, hc, false_or] at this
  exact brk_zero p q hq this

/-- `(p,ν) ↦ L_c(p,ν)`; its kernel is `S_B^{(c)}`. -/
noncomputable def LcMap (a c : ℂ) (B : ℤ →₀ ℂ) : ((ℤ →₀ ℂ) × ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  (lmulR (DL a B) + c • (lmulR B ∘ₗ DL 0)) ∘ₗ LinearMap.fst ℂ _ ℂ -
    (LinearMap.smulRight LinearMap.id B) ∘ₗ LinearMap.snd ℂ _ ℂ

lemma LcMap_apply (a c : ℂ) (B : ℤ →₀ ℂ) (x : (ℤ →₀ ℂ) × ℂ) : LcMap a c B x = LcL a c x.2 x.1 B := by
  simp [LcMap, LcL, lmulR_apply]

attribute [local irreducible] LcMap

/-- abstract step: a space with a functional whose kernel is spanned by one vector has rank `≤ 2`. -/
lemma rank_le_two_of {V : Type} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] ℂ)
    (hker : ∃ v0 : V, ∀ v, f v = 0 → ∃ r : ℂ, r • v0 = v) : Module.rank ℂ V ≤ 2 := by
  have hsum := LinearMap.rank_range_add_rank_ker f
  have h1 : Module.rank ℂ (LinearMap.range f) ≤ 1 := by
    have := Submodule.rank_le (LinearMap.range f); rwa [Module.rank_self] at this
  have h2 : Module.rank ℂ (LinearMap.ker f) ≤ 1 := by
    apply rank_le_one_iff.2
    obtain ⟨v0, hv0⟩ := hker
    by_cases hz : ∃ w : LinearMap.ker f, w ≠ 0
    · obtain ⟨w, hw⟩ := hz
      obtain ⟨r0, hr0⟩ := hv0 w (LinearMap.mem_ker.1 w.2)
      have hr0' : r0 ≠ 0 := by
        rintro rfl; apply hw; ext; simp [← hr0]
      refine ⟨w, fun v => ?_⟩
      obtain ⟨r, hr⟩ := hv0 v (LinearMap.mem_ker.1 v.2)
      refine ⟨r / r0, ?_⟩
      ext; simp only [Submodule.coe_smul, ← hr0, ← hr, smul_smul]; congr 1; field_simp
    · push Not at hz
      exact ⟨0, fun v => ⟨0, by rw [hz v]; simp⟩⟩
  rw [← hsum]
  calc Module.rank ℂ (LinearMap.range f) + Module.rank ℂ (LinearMap.ker f) ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := one_add_one_eq_two

/-- Proposition prop:SB (B): `dim S_B^{(c)} ≤ 2` for `c ≠ 0`, `B ≠ 0`. -/
theorem SB_B_rank (a c : ℂ) (hc : c ≠ 0) (B : ℤ →₀ ℂ) (hB : B ≠ 0) :
    Module.rank ℂ (LinearMap.ker (LcMap a c B)) ≤ 2 := by
  let S := LinearMap.ker (LcMap a c B)
  refine rank_le_two_of (V := S) ((LinearMap.snd ℂ _ ℂ).comp S.subtype) ?_
  have mem : ∀ w : S, (w : (ℤ →₀ ℂ) × ℂ).2 = 0 → LcL a c 0 (w : (ℤ →₀ ℂ) × ℂ).1 B = 0 := by
    intro w hw
    have hS := w.2; rw [LinearMap.mem_ker, LcMap_apply, hw] at hS; exact hS
  by_cases hex : ∃ v : S, (v : (ℤ →₀ ℂ) × ℂ).2 = 0 ∧ (v : (ℤ →₀ ℂ) × ℂ).1 ≠ 0
  · obtain ⟨v0, hv0, hq⟩ := hex
    refine ⟨v0, fun v hv => ?_⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply] at hv
    obtain ⟨l, hl⟩ := SB_B_ker a c hc _ _ B hB hq (mem v hv) (mem v0 hv0)
    refine ⟨l, ?_⟩
    ext
    · simp [hl]
    · simp [hv, hv0]
  · push Not at hex
    refine ⟨0, fun v hv => ⟨0, ?_⟩⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply] at hv
    ext
    · simp [hex v hv]
    · simp [hv]

/-! ### Proposition prop:SB (C) -/

/-- a non-monomial is not killed by `D_a` -/
lemma DL_ne_zero_of_twoPt (a : ℂ) (B : ℤ →₀ ℂ) (hB : TwoPt B) : DL a B ≠ 0 :=
  fun h => DL_ker_not_twoPt a B h hB

/-- Proposition prop:SB (C): `c = 0`, `wid(B) ≥ 1`. Then `S_B^{(0)} = {(ν p_B, ν)}` if
`D_a(B) p_B = B` for some `p_B` (i.e. `D_a(B) | B`), and `S_B^{(0)} = 0` otherwise. -/
theorem SB_C (a : ℂ) (B : ℤ →₀ ℂ) (hB : TwoPt B) :
    (∀ p ν, LcL a 0 ν p B = 0 → p = 0 ∧ ν = 0) ∨
      ∃ pB, lmul pB (DL a B) = B ∧ ∀ p ν, LcL a 0 ν p B = 0 ↔ p = ν • pB := by
  have hD := DL_ne_zero_of_twoPt a B hB
  have hB0 := hB.ne_zero
  have eq0 : ∀ p ν, LcL a 0 ν p B = 0 ↔ lmul p (DL a B) = ν • B := by
    intro p ν; simp [LcL, sub_eq_zero]
  by_cases hdiv : ∃ pB, lmul pB (DL a B) = B
  · obtain ⟨pB, hpB⟩ := hdiv
    right; refine ⟨pB, hpB, fun p ν => ?_⟩
    rw [eq0]; constructor
    · intro h
      have : lmul (DL a B) p = lmul (DL a B) (ν • pB) := by
        rw [lmul_comm, h, lmul_smul_right, lmul_comm, hpB]
      exact lmul_cancel_left _ _ _ hD this
    · rintro rfl; rw [lmul_smul_left, hpB]
  · left; intro p ν h
    rw [eq0] at h
    by_cases hν : ν = 0
    · subst hν; rw [zero_smul] at h
      exact ⟨((lmul_eq_zero_iff _ _).1 h).resolve_right hD, rfl⟩
    · exfalso; apply hdiv; refine ⟨ν⁻¹ • p, ?_⟩
      rw [lmul_smul_left, h, smul_smul, inv_mul_cancel₀ hν, one_smul]

/-! ### Derivations of `W_u(a,-1)` in Laurent form -/

/-- for `z = p + kη`, `u = A + Bη`: `ad z + νD_I ∈ Der W_u(a,-1)` iff `D_0(pA) = 0` and
`D_a(pB + kA) = νB` (Corollary cor:TPdelta (A)(i) for `b = -1`). -/
theorem der_u_iff (a ν : ℂ) (p k A B : ℤ →₀ ℂ) :
    (∀ x y, (br a (-1) (witt p + eta k) + ν • DI) (dotU (witt A + eta B) x y) =
        dotU (witt A + eta B) ((br a (-1) (witt p + eta k) + ν • DI) x) y +
          dotU (witt A + eta B) x ((br a (-1) (witt p + eta k) + ν • DI) y)) ↔
      (DL 0 (lmul p A) = 0 ∧ DL a (lmul p B + lmul k A) = ν • B) := by
  rw [der_dotU_iff]
  have e1 : Dfull a (st (witt p + eta k) (witt A + eta B)) =
      witt (DL 0 (lmul p A)) + eta (DL a (lmul p B + lmul k A)) := by
    simp only [map_add, LinearMap.add_apply, st_ww, st_wI, st_Iw, st_eta_eta, add_zero,
      Dfull_witt', Dfull_eta']
    rw [lmul_comm A k]; abel
  have e2 : ν • DI (witt A + eta B) = witt 0 + eta (ν • B) := by
    simp [map_add, DI_witt, DI_eta]
  rw [e1, e2]
  constructor
  · intro h; obtain ⟨h1, h2⟩ := witt_eta_inj h; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-! ### Theorem thm:der-classes (B)(ii) -/

/-- Theorem thm:der-classes (B)(ii), first part: for `wid(B) ≥ 1`, `(p,0) ∈ S_B` forces `p = 0`;
hence `(p,ν) ↦ ν` is injective on `S_B` and `dim S_B ≤ 1`. -/
theorem der_classes_Bii_inj (a : ℂ) (B : ℤ →₀ ℂ) (hB : TwoPt B) (p q : ℤ →₀ ℂ) (ν : ℂ)
    (hp : DL a (lmul p B) = ν • B) (hq : DL a (lmul q B) = ν • B) : p = q := by
  by_contra hne
  have hd : p - q ≠ 0 := sub_ne_zero.2 hne
  have h0 : DL a (lmul (p - q) B) = 0 := by rw [lmul_sub_left, map_sub, hp, hq, sub_self]
  exact DL_ker_not_twoPt a _ h0 (twoPt_lmul _ _ hd hB)

/-- Theorem thm:der-classes (B)(ii), `a ∉ ℤ`: `S_B = 0`. -/
theorem der_classes_Bii_nonint (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (B : ℤ →₀ ℂ) (hB : TwoPt B)
    (p : ℤ →₀ ℂ) (ν : ℂ) (h : DL a (lmul p B) = ν • B) : p = 0 ∧ ν = 0 := by
  have hB0 := hB.ne_zero
  by_cases hp : p = 0
  · subst hp; rw [lmul_zero_left, map_zero] at h
    exact ⟨rfl, ((smul_eq_zero.1 h.symm).resolve_right hB0)⟩
  exfalso
  obtain ⟨hpt, hps⟩ := dtop_spec p hp
  obtain ⟨hpb, hpbs⟩ := dbot_spec p hp
  obtain ⟨hBt, hBs⟩ := dtop_spec B hB0
  obtain ⟨hBb, hBbs⟩ := dbot_spec B hB0
  have T := lmul_dtop p B hp hB0
  have Bo := lmul_dbot p B hp hB0
  -- top degree of `p` is `≤ 0`
  have htop : dtop p ≤ 0 := by
    by_contra hc; push Not at hc
    have := congrArg (fun Y : ℤ →₀ ℂ => Y (dtop p + dtop B)) h
    simp only [DL_apply, T.1, Finsupp.smul_apply, smul_eq_mul] at this
    have hz : B (dtop p + dtop B) = 0 := by by_contra h'; have := hBs _ h'; omega
    rw [hz, mul_zero] at this
    exact mul_ne_zero (mul_ne_zero (ha (dtop p + dtop B)) hpt) hBt (by linear_combination this)
  have hbot : 0 ≤ dbot p := by
    by_contra hc; push Not at hc
    have := congrArg (fun Y : ℤ →₀ ℂ => Y (dbot p + dbot B)) h
    simp only [DL_apply, Bo.1, Finsupp.smul_apply, smul_eq_mul] at this
    have hz : B (dbot p + dbot B) = 0 := by by_contra h'; have := hBbs _ h'; omega
    rw [hz, mul_zero] at this
    exact mul_ne_zero (mul_ne_zero (ha (dbot p + dbot B)) hpb) hBb (by linear_combination this)
  -- so `p = p₀` is a constant
  have hpc : p = single 0 (p 0) := by
    ext j; by_cases hj : p j = 0
    · rw [hj, single_apply]; split_ifs with h' <;> simp_all
    · have := hps j hj; have := hpbs j hj
      rw [show j = 0 by omega]; simp
  obtain ⟨i, j, hij, hi, hj⟩ := hB
  rw [hpc] at h
  have ci := congrArg (fun Y : ℤ →₀ ℂ => Y i) h
  have cj := congrArg (fun Y : ℤ →₀ ℂ => Y j) h
  simp only [DL_apply, lmul_single_left, sub_zero, Finsupp.smul_apply, smul_eq_mul] at ci cj
  have e1 : ((i:ℂ) + a) * p 0 = ν := mul_right_cancel₀ hi (by linear_combination ci)
  have e2 : ((j:ℂ) + a) * p 0 = ν := mul_right_cancel₀ hj (by linear_combination cj)
  have e3 : ((i:ℂ) - j) * p 0 = 0 := by linear_combination e1 - e2
  have hij' : (i:ℂ) - j ≠ 0 := by
    intro h'; have : (i:ℂ) = j := by linear_combination h'
    have : i = j := by exact_mod_cast this
    omega
  have hp0 : p 0 = 0 := (mul_eq_zero.1 e3).resolve_left hij'
  apply hp; rw [hpc, hp0, single_zero]

/-- `D_a^{-1}B = ∑_{j ≠ -a} β_j/(j+a) t^j` (division by `0` gives `0` in Lean). -/
noncomputable def Dainv (a : ℂ) (B : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  B.support.sum (fun j => single j (B j / ((j:ℂ) + a)))

lemma Dainv_apply (a : ℂ) (B : ℤ →₀ ℂ) (N : ℤ) : Dainv a B N = B N / ((N:ℂ) + a) := by
  simp only [Dainv, Finsupp.finsetSum_apply, single_apply]
  rw [Finset.sum_eq_single N]
  · simp
  · intro j _ hj; simp [hj, Ne.symm hj]
  · intro hN; simp [Finsupp.notMem_support_iff.1 hN]

/-- `D_a(D_a^{-1}B) = B - β_{-a}t^{-a}` -/
lemma DL_Dainv (A0 : ℤ) (B : ℤ →₀ ℂ) : DL (A0:ℂ) (Dainv (A0:ℂ) B) = B - single (-A0) (B (-A0)) := by
  ext N; rw [DL_apply, Dainv_apply]
  simp only [Finsupp.sub_apply, single_apply]
  by_cases hN : N = -A0
  · subst hN; simp
  · have : (N:ℂ) + A0 ≠ 0 := by
      intro h; apply hN; have : ((N + A0 : ℤ) : ℂ) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.1 this; omega
    rw [if_neg (Ne.symm hN)]; field_simp; ring

/-- Theorem thm:der-classes (B)(ii), `a = A0 ∈ ℤ`: `(p,1) ∈ S_B` iff `β_{-a} = 0` and
`pB = D_a^{-1}B + κt^{-a}` for some `κ` (i.e. `B | D_a^{-1}B + κt^{-a}`, `p = p_B`). -/
theorem der_classes_Bii_int (A0 : ℤ) (B p : ℤ →₀ ℂ) :
    DL (A0:ℂ) (lmul p B) = B ↔ B (-A0) = 0 ∧ ∃ κ : ℂ, lmul p B = Dainv (A0:ℂ) B + single (-A0) κ := by
  constructor
  · intro h
    have hc : B (-A0) = 0 := by
      have := congrArg (fun Y : ℤ →₀ ℂ => Y (-A0)) h
      simp only [DL_apply] at this; push_cast at this; simp at this; exact this.symm
    refine ⟨hc, (lmul p B - Dainv (A0:ℂ) B) (-A0), ?_⟩
    have hk : DL (A0:ℂ) (lmul p B - Dainv (A0:ℂ) B) = 0 := by
      rw [map_sub, h, DL_Dainv, hc, single_zero, sub_zero, sub_self]
    have := DL_ker_eq _ _ hk (-A0) (by push_cast; ring)
    rw [← this]; abel
  · rintro ⟨hc, κ, h⟩
    rw [h, map_add, DL_Dainv, hc, single_zero, sub_zero, DL_single]; push_cast; simp

/-- uniqueness of `κ` in (B)(ii): two values would make `B` divide a monomial. -/
theorem der_classes_Bii_kappa (A0 : ℤ) (B p : ℤ →₀ ℂ) (hB : TwoPt B) (κ κ' : ℂ)
    (h : lmul p B = Dainv (A0:ℂ) B + single (-A0) κ) (q : ℤ →₀ ℂ)
    (h' : lmul q B = Dainv (A0:ℂ) B + single (-A0) κ') : κ = κ' := by
  by_contra hne
  have e : lmul (p - q) B = single (-A0) (κ - κ') := by
    rw [lmul_sub_left, h, h', single_sub]; abel
  have hpq : p - q ≠ 0 := by
    intro h0; rw [h0, lmul_zero_left] at e
    exact sub_ne_zero.2 hne (by simpa using congrArg (fun Y : ℤ →₀ ℂ => Y (-A0)) e.symm)
  obtain ⟨i, j, hij, hi, hj⟩ := twoPt_lmul _ _ hpq hB
  rw [e, single_apply] at hi hj
  split_ifs at hi hj with h1 h2 <;> first | omega | simp_all

/-! ### Theorem thm:der-classes (C): monomial `A = c t^m` -/

/-- `D_0(p·ct^m) = 0` iff `p = λ t^{-m}`. -/
lemma D0_mono (c : ℂ) (hc : c ≠ 0) (m : ℤ) (p : ℤ →₀ ℂ) :
    DL 0 (lmul p (single m c)) = 0 ↔ p = single (-m) (p (-m)) := by
  constructor
  · intro h
    ext j
    have := congrArg (fun Y : ℤ →₀ ℂ => Y (j + m)) h
    simp only [DL_apply, lmul_comm p, lmul_single_left, add_zero, Finsupp.zero_apply,
      add_sub_cancel_right] at this
    rw [single_apply]; split_ifs with hj
    · subst hj; rfl
    · have h1 : ((j + m : ℤ) : ℂ) ≠ 0 := by
        intro h'; apply hj; have := Int.cast_eq_zero.1 h'; omega
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1)).resolve_left hc
  · intro h; rw [h, lmul_single_single, DL_single]; simp

lemma lmul_mono_cancel (k : ℤ →₀ ℂ) (m : ℤ) (c : ℂ) (hc : c ≠ 0) :
    lmul (lmul k (single m c)) (single (-m) c⁻¹) = k := by
  rw [lmul_assoc, lmul_single_single, show m + -m = 0 by ring, mul_inv_cancel₀ hc, lmul_comm,
    lmul_one_left]

/-- Theorem thm:der-classes (C), `u = ct^m`, `a ∉ ℤ`: `Der = span{ad L_{-m}, D_I}`. -/
theorem der_classes_C1 (a : ℂ) (ha : ∀ n : ℤ, (n:ℂ) + a ≠ 0) (c : ℂ) (hc : c ≠ 0) (m : ℤ) (ν : ℂ)
    (p k : ℤ →₀ ℂ) :
    (DL 0 (lmul p (single m c)) = 0 ∧ DL a (lmul p 0 + lmul k (single m c)) = ν • (0 : ℤ →₀ ℂ)) ↔
      (p = single (-m) (p (-m)) ∧ k = 0) := by
  rw [D0_mono c hc m p, lmul_zero_right, zero_add, smul_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := DL_ker_zero a ha _ h2
    rw [← lmul_mono_cancel k m c hc, this, lmul_zero_left]
  · rintro ⟨h1, rfl⟩; exact ⟨h1, by rw [lmul_zero_left, map_zero]⟩

/-- Theorem thm:der-classes (C), `u = ct^m`, `a = A0 ∈ ℤ`:
`Der = span{ad L_{-m}, ad I_{-a-m}, D_I}`. -/
theorem der_classes_C2 (A0 : ℤ) (c : ℂ) (hc : c ≠ 0) (m : ℤ) (ν : ℂ) (p k : ℤ →₀ ℂ) :
    (DL 0 (lmul p (single m c)) = 0 ∧ DL (A0:ℂ) (lmul p 0 + lmul k (single m c)) = ν • (0 : ℤ →₀ ℂ)) ↔
      (p = single (-m) (p (-m)) ∧ k = single (-A0 - m) (k (-A0 - m))) := by
  rw [D0_mono c hc m p, lmul_zero_right, zero_add, smul_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hZ := DL_ker_eq _ _ h2 (-A0) (by push_cast; ring)
    have e := lmul_mono_cancel k m c hc
    rw [hZ, lmul_single_single] at e
    rw [← e, show -A0 + -m = -A0 - m by ring]; simp
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, lmul_single_single, DL_single]; push_cast; simp

/-- Theorem thm:der-classes (C), `u = ct^m + t^{-a}η`, `a = A0 ∈ ℤ`:
`Der = span{ad L_{-m} - c^{-1} ad I_{-a-2m}, ad I_{-a-m}}`. -/
theorem der_classes_C3 (A0 : ℤ) (c : ℂ) (hc : c ≠ 0) (m : ℤ) (ν : ℂ) (p k : ℤ →₀ ℂ) :
    (DL 0 (lmul p (single m c)) = 0 ∧
        DL (A0:ℂ) (lmul p (single (-A0) 1) + lmul k (single m c)) = ν • single (-A0) 1) ↔
      (ν = 0 ∧ ∃ l κ : ℂ, p = single (-m) l ∧
        k = single (-A0 - m) κ - single (-A0 - 2 * m) (l / c)) := by
  rw [D0_mono c hc m p]
  constructor
  · rintro ⟨h1, h2⟩
    have hν : ν = 0 := by
      have := congrArg (fun Y : ℤ →₀ ℂ => Y (-A0)) h2
      simp only [DL_apply, Finsupp.smul_apply, smul_eq_mul] at this
      push_cast at this; simpa using this.symm
    subst hν
    rw [zero_smul] at h2
    set Z := lmul p (single (-A0) 1) + lmul k (single m c)
    have hZ := DL_ker_eq _ _ h2 (-A0) (by push_cast; ring)
    refine ⟨rfl, p (-m), Z (-A0) / c, h1, ?_⟩
    have ek : lmul k (single m c) = Z - lmul p (single (-A0) 1) := by simp [Z]
    have e := lmul_mono_cancel k m c hc
    rw [ek, hZ, h1, lmul_single_single, lmul_sub_left, lmul_single_single, lmul_single_single] at e
    rw [← e, show -A0 + -m = -A0 - m by ring, show -m + -A0 + -m = -A0 - 2*m by ring, div_eq_mul_inv,
      div_eq_mul_inv, mul_one]
  · rintro ⟨rfl, l, κ, hp, hk⟩
    refine ⟨by rw [hp]; simp, ?_⟩
    rw [hp, hk, zero_smul, lmul_sub_left, lmul_single_single, lmul_single_single, lmul_single_single]
    have e1 : -m + -A0 = -A0 - 2 * m + m := by ring
    rw [e1, show l / c * c = l * 1 by field_simp, map_add, map_sub, DL_single, DL_single,
      show -A0 - m + m = -A0 by ring]
    push_cast; simp

/-! ### Theorem thm:der-classes (D): `wid(A) ≥ 1` -/

/-- an admissible window always exists -/
lemma exists_admissible (a : ℂ) (d : ℤ) (hd : 1 ≤ d) : ∃ j0, Admissible a j0 d := by
  by_cases h : ∃ n : ℤ, (n:ℂ) + a = 0
  · obtain ⟨n, hn⟩ := h
    refine ⟨n, fun n' hn' => ?_⟩
    have : (n':ℂ) = n := by linear_combination hn' - hn
    have : n' = n := by exact_mod_cast this
    omega
  · push Not at h; exact ⟨0, fun n hn => absurd hn (h n)⟩

lemma D0_twoPt (A p : ℤ →₀ ℂ) (hA : TwoPt A) (h : DL 0 (lmul p A) = 0) : p = 0 := by
  by_contra hp; exact DL_ker_not_twoPt 0 _ h (twoPt_lmul p A hp hA)

lemma twoPt_of_win {A : ℤ →₀ ℂ} {m0 d : ℤ} (hA : HasWin A m0 d) (hd : 1 ≤ d) : TwoPt A :=
  ⟨m0, m0 + d, by omega, hA.1, hA.2.1⟩

/-- Theorem thm:der-classes (D), `B = 0`: `Der W_{(A,0)} = ℂD_I`. -/
theorem der_classes_D0 (a : ℂ) (A : ℤ →₀ ℂ) (m0 d : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d) (ν : ℂ)
    (p k : ℤ →₀ ℂ) :
    (DL 0 (lmul p A) = 0 ∧ DL a (lmul p 0 + lmul k A) = ν • (0 : ℤ →₀ ℂ)) ↔ (p = 0 ∧ k = 0) := by
  obtain ⟨j0, hJ⟩ := exists_admissible a d hd
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨D0_twoPt A p (twoPt_of_win hA hd) h1, window_unique a A m0 d j0 hA hd hJ k ?_⟩
    rw [lmul_zero_right, zero_add, smul_zero] at h2; rw [h2]; intro j hj; simp at hj
  · rintro ⟨rfl, rfl⟩; simp [lmul_zero_left, lmul_zero_right]

/-- Theorem thm:der-classes (D), `B ∈ ℂ[t^{±1}]_J \ {0}`: `Der W_{(A,B)} = 0`. -/
theorem der_classes_D1 (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B : ℤ →₀ ℂ) (hB : B ≠ 0) (hBJ : InJ j0 d B) (ν : ℂ) (p k : ℤ →₀ ℂ) :
    (DL 0 (lmul p A) = 0 ∧ DL a (lmul p B + lmul k A) = ν • B) ↔ (p = 0 ∧ k = 0 ∧ ν = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hp := D0_twoPt A p (twoPt_of_win hA hd) h1
    subst hp
    rw [lmul_zero_left, zero_add] at h2
    have hk : k = 0 := window_unique a A m0 d j0 hA hd hJ k (by
      rw [h2]; intro j hj; apply hBJ j; intro h0; apply hj; simp [h0])
    subst hk
    rw [lmul_zero_left, map_zero] at h2
    exact ⟨rfl, rfl, (smul_eq_zero.1 h2.symm).resolve_right hB⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp [lmul_zero_left]

/-- `B ∉ D_a(A·ℂ[t^{±1}])` for `B ∈ ℂ[t^{±1}]_J \ {0}` (the equivalence stated in (D)). -/
theorem inJ_not_image (a : ℂ) (A : ℤ →₀ ℂ) (m0 d j0 : ℤ) (hA : HasWin A m0 d) (hd : 1 ≤ d)
    (hJ : Admissible a j0 d) (B : ℤ →₀ ℂ) (hB : B ≠ 0) (hBJ : InJ j0 d B) :
    ¬ ∃ k, DL a (lmul k A) = B := by
  rintro ⟨k, hk⟩
  have := window_unique a A m0 d j0 hA hd hJ k (by rw [hk]; exact hBJ)
  subst this; rw [lmul_zero_left, map_zero] at hk; exact hB hk.symm

/-! ### Theorem thm:TPQDer (C), explicit form -/

/-- the `F`-component of `𝔭₁(K₂)`: `P + Qη ↦ (K₂·D_0²P)η` -/
noncomputable def P1 (K2 : ℤ →₀ ℂ) : W →ₗ[ℂ] W :=
  st (eta K2) ∘ₗ Dfull 0 ∘ₗ Dfull 0 ∘ₗ (LinearMap.id - DI)

/-- `F = ad(p+kη) + νD_I + O + R'_v + R_{Kη} + 𝔭₁(K₂)` for `b = 1`, `a = A0 ∈ ℤ`. -/
noncomputable def Fcirc (A0 : ℤ) (ν : ℂ) (p k v K K2 : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  br (A0:ℂ) 1 (witt p + eta k) + ν • DI + O + Rpr 1 v + st (eta K) + P1 K2

@[simp] lemma epsA_zero (A0 : ℤ) : epsA A0 0 = 0 := by simp [epsA]
lemma epsA_witt (A0 : ℤ) (P : ℤ →₀ ℂ) : epsA A0 (witt P) = 0 := by simp [epsA, witt_apply_true]
lemma epsA_eta (A0 : ℤ) (Q : ℤ →₀ ℂ) : epsA A0 (eta Q) = Q (-A0) := by simp [epsA, eta_apply_true]

lemma epsA_Fcirc_witt (A0 : ℤ) (ν : ℂ) (p k v K K2 : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W)
    (hO : ∀ x, epsA A0 (O x) = 0) (n : ℤ) :
    epsA A0 (Fcirc A0 ν p k v K K2 O (witt (single n 1))) =
      K (-A0 - n) + (n:ℂ)^2 * K2 (-A0 - n) := by
  simp only [Fcirc, P1, Rpr, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply, DI_witt, sub_zero, map_zero, smul_zero, epsA_add,
    epsA_sub, epsA_smul, epsA_br, hO, st_ww, epsA_witt, epsA_zero, st_Iw, epsA_eta, Dfull_witt', DL_single]
  rw [lmul_single_left, lmul_single_left]; push_cast; ring_nf

lemma epsA_Fcirc_eta (A0 : ℤ) (ν : ℂ) (p k v K K2 : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W)
    (hO : ∀ x, epsA A0 (O x) = 0) (m : ℤ) :
    epsA A0 (Fcirc A0 ν p k v K K2 O (eta (single m 1))) =
      ν * (single m (1:ℂ)) (-A0) - v (-A0 - m) := by
  simp only [Fcirc, P1, Rpr, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply, DI_eta, sub_self, map_zero, smul_zero, epsA_add,
    epsA_sub, epsA_smul, epsA_br, hO, st_wI, epsA_eta, epsA_zero, st_eta_eta, add_zero, zero_add, one_smul]
  rw [lmul_comm, lmul_single_left]; ring

/-- Theorem thm:TPQDer (C), explicit part: `ε_a ∘ F = κ ε_a` for some `κ` iff `v = v_0` is a
constant and `K = -D_a²(K₂)`; then `κ = ν - v_0`. -/
theorem TPQDer_C_eps (A0 : ℤ) (ν : ℂ) (p k v K K2 : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W)
    (hO : ∀ x, epsA A0 (O x) = 0) :
    (∃ κ : ℂ, ∀ x, epsA A0 (Fcirc A0 ν p k v K K2 O x) = κ * epsA A0 x) ↔
      ((∀ i, i ≠ 0 → v i = 0) ∧ ∀ j, K j = -(((j:ℂ) + A0)^2) * K2 j) := by
  constructor
  · rintro ⟨κ, hκ⟩
    constructor
    · intro i hi
      have := hκ (eta (single (-A0 - i) 1))
      rw [epsA_Fcirc_eta A0 ν p k v K K2 O hO, epsA_eta] at this
      simp only [single_apply, show ¬ (-A0 - i = -A0) by omega, ite_false, mul_zero, zero_sub,
        show -A0 - (-A0 - i) = i by ring] at this
      simpa using this
    · intro j
      have := hκ (witt (single (-A0 - j) 1))
      rw [epsA_Fcirc_witt A0 ν p k v K K2 O hO, epsA_witt, mul_zero,
        show -A0 - (-A0 - j) = j by ring] at this
      push_cast at this; linear_combination this
  · rintro ⟨hv, hK⟩
    refine ⟨ν - v 0, fun x => ?_⟩
    induction x using Finsupp.induction_linear with
    | zero => simp [epsA]
    | add f g hf hg => rw [map_add, epsA_add, epsA_add, hf, hg]; ring
    | single i c =>
      obtain ⟨_|_, n⟩ := i
      · have e : single (false, n) c = c • witt (single n 1) := by simp
        rw [e, map_smul, epsA_smul, epsA_smul, epsA_Fcirc_witt A0 ν p k v K K2 O hO, epsA_witt, hK]
        push_cast; ring
      · have e : single (true, n) c = c • eta (single n 1) := by simp
        rw [e, map_smul, epsA_smul, epsA_smul, epsA_Fcirc_eta A0 ν p k v K K2 O hO, epsA_eta]
        by_cases hn : n = -A0
        · subst hn; simp [mul_comm]
        · rw [hv (-A0 - n) (by omega)]
          simp [single_apply, Ne.symm hn, hn]

/-- Theorem thm:TPQDer (C): `(D,F)` (with `F` in the form (eq:qder-form)) is a quasi-derivation
of `(W(a,1), ∘_w)` (`a = A0 ∈ ℤ`, `w ≠ 0`) iff `v = v_0` is a constant, `K = -D_a²(K₂)`, and
`D(w) = 2(ν - v_0)w`. -/
theorem TPQDer_C (A0 : ℤ) (ν : ℂ) (p k v K K2 : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W)
    (hO : ∀ x, epsA A0 (O x) = 0) (w : W) (hw : w ≠ 0) (D : W →ₗ[ℂ] W) :
    (∀ x y, D (circ A0 w x y) = circ A0 w (Fcirc A0 ν p k v K K2 O x) y +
        circ A0 w x (Fcirc A0 ν p k v K K2 O y)) ↔
      ((∀ i, i ≠ 0 → v i = 0) ∧ (∀ j, K j = -(((j:ℂ) + A0)^2) * K2 j) ∧ D w = (2 * (ν - v 0)) • w) := by
  have hε : ∃ x0, (Finsupp.lapply (true, -A0) : W →ₗ[ℂ] ℂ) x0 ≠ 0 := ⟨single (true, -A0) 1, by simp⟩
  have base := circ_qder_iff (Finsupp.lapply (true, -A0)) hε w hw D (Fcirc A0 ν p k v K K2 O)
  simp only [Finsupp.lapply_apply] at base
  simp only [circ_apply, epsA]
  rw [base]
  have κval : ∀ κ : ℂ, (∀ x, (Fcirc A0 ν p k v K K2 O x) (true, -A0) = κ * x (true, -A0)) →
      κ = ν - v 0 := by
    intro κ hκ
    have := hκ (eta (single (-A0) 1))
    have h2 := epsA_Fcirc_eta A0 ν p k v K K2 O hO (-A0)
    simp only [epsA] at h2
    rw [h2] at this; simp [eta_apply_true] at this; linear_combination -this
  have ex := TPQDer_C_eps A0 ν p k v K K2 O hO
  simp only [epsA] at ex
  constructor
  · rintro ⟨κ, hκ, hD⟩
    have := ex.1 ⟨κ, hκ⟩
    exact ⟨this.1, this.2, by rw [hD, κval κ hκ]⟩
  · rintro ⟨hv, hK, hD⟩
    obtain ⟨κ, hκ⟩ := ex.2 ⟨hv, hK⟩
    exact ⟨κ, hκ, by rw [hD, κval κ hκ]⟩

/-- Corollary cor:TPdelta (A)(iii): `d = ad(p+kη) + νD_I + O` (with `ε_a ∘ O = 0`) is a derivation
of `(W(a,1), ∘_w)` iff `d(w) = 2νw`. -/
theorem TPdelta_Aiii (A0 : ℤ) (ν : ℂ) (p k : ℤ →₀ ℂ) (O : W →ₗ[ℂ] W)
    (hO : ∀ x, epsA A0 (O x) = 0) (w : W) (hw : w ≠ 0) :
    (∀ x y, (br (A0:ℂ) 1 (witt p + eta k) + ν • DI + O) (circ A0 w x y) =
        circ A0 w ((br (A0:ℂ) 1 (witt p + eta k) + ν • DI + O) x) y +
        circ A0 w x ((br (A0:ℂ) 1 (witt p + eta k) + ν • DI + O) y)) ↔
      (br (A0:ℂ) 1 (witt p + eta k) + ν • DI + O) w = (2 * ν) • w := by
  have e : Fcirc A0 ν p k 0 0 0 O = br (A0:ℂ) 1 (witt p + eta k) + ν • DI + O := by
    apply LinearMap.ext; intro x
    simp [Fcirc, P1, Rpr, map_zero]
  have := TPQDer_C A0 ν p k 0 0 0 O hO w hw (br (A0:ℂ) 1 (witt p + eta k) + ν • DI + O)
  rw [e] at this
  rw [this]; simp

end Wab
