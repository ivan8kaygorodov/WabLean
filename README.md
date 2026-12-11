# WabLean — a Lean 4 formalization of transposed δ-Poisson structures on W(a,b)

[![Build and audit](https://github.com/ivan8kaygorodov/WabLean/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan8kaygorodov/WabLean/actions/workflows/ci.yml)

This repository is a complete Lean 4 + Mathlib formalization of the paper

> I. Kaygorodov, R. Lubkov, I. Shiringovskiy,
> *Transposed δ-Poisson structures on the Witt-type algebras W(a,b)*.

All 65 numbered statements of the paper are in Lean. 59 are proved completely. For the 6 results
the paper cites from [kks26], [bav16], [tan18], the inclusion "⊇" is proved and the cited part is
an explicit hypothesis of the theorems that use it, never an `axiom`. The project contains
no `sorry`, `admit` or `axiom`.

Русская версия: [README.ru.md](README.ru.md).

## Build

Requirements: [elan](https://github.com/leanprover/elan), git, about 8 GB of disk space for the Mathlib cache.

```bash
git clone https://github.com/ivan8kaygorodov/WabLean.git && cd WabLean
lake exe cache get      # download prebuilt Mathlib v4.36.0 (a few minutes)
lake build              # build all 69 modules
```

Versions: Lean `v4.36.0` (`lean-toolchain`), Mathlib `v4.36.0` (`lakefile.toml`, `lake-manifest.json`).
On Windows a parallel build may stop with `failed to read file '….olean.private'`. This is a file-system
hiccup, not a code error: run `lake build` again and it continues where it stopped.

## Check it yourself

```bash
lake env lean Audit.lean > axioms_audit.txt   # 406 × #print axioms
grep -rnE "sorry|admit|^axiom" WabLean          # no output
```

Expected result: 401 theorems depend only on `[propext, Classical.choice, Quot.sound]`, and 5 abstract
lemmas (`WabAbstract.conj_*`, `qaut_*`) depend on fewer axioms. The reference output is `axioms_audit.txt`.
The GitHub Actions workflow in `.github/workflows/ci.yml` repeats the build and the audit on every push.

Negative controls (for instance, a proof that the illustrative value printed in the proof of Lemma `Rw`
is false) and non-vacuity checks are in `WabLean/Checks/Part1.lean` … `Part9.lean`. They are compiled by
`lake build`.

## Layout

```
WabLean/
├── lakefile.toml, lean-toolchain, lake-manifest.json
├── WabLean.lean          root module, imports every theorem module
├── Audit.lean            axiom audit (406 × #print axioms)
├── axioms_audit.txt      reference output of the audit
└── WabLean/
    ├── Core.lean … P9CircShift.lean   60 modules with definitions and theorems
    ├── Checks.lean                    imports all checks
    └── Checks/Part1…Part9.lean        negative controls and #print axioms
```

The model: `W = Bool × ℤ →₀ ℂ`, where `(false, n)` is `L_n` and `(true, m)` is `I_m`. `br a b` is the
bracket of W(a,b), `st` is the standard product, `witt P + eta Q` is `P + Qη` for Laurent polynomials
`P, Q : ℤ →₀ ℂ`. Two algebras are isomorphic (`IsoP a b m m'`) if some bijective automorphism of the Lie
algebra W(a,b) maps the product `m` to `m'`.

## Where to find the statements of the paper

| Section | Statements | Modules |
|---|---|---|
| §1 Preliminaries | Lemma `basic` (A); (B), (C) | `Core`; `P8Basic` |
| | Lemma `Rw` | `Core` |
| | "⊇" in the cited `LieDer`, `half`, `WittQDer`, `LieQDer`, `TdPstructures`; `LieDelta` for δ = 0 | `Structures`, `P8Delta` |
| §2 Quasi-automorphisms | Lemmas `conj`, `qaut-suff`, `commutant`; Prop. `WittQAut` | `Twists`, `P4Commutant`, `P5*` |
| | Thm `LieQAut` (all cases), Cor. `LieAut`, `LieQAut-m` | `P5Step1` … `P5LieAut`, `P6AutG` |
| §3 Isomorphism problem | Lemmas `sigma`, `transport`, Ex. `inner`, Thm `iso` | `Core`, `Structures`, `P2Aut`, `P5Iso`, `P9Iso` |
| | Lemmas `window`, `HA`; Cor. `psi` | `P4Laurent`, `P4AutClasses`, `P8Psi` |
| | Thm `normalB` | `P9NormalB` |
| | Thm `monomial` (table of normal forms) | `P9Monomial` |
| | Thm `typeIII`, Prop. `flip`, Ex. `typeIII` | `P9TypeIII`, `P9ExIII` |
| | Thm `classcirc` (with the reduction to a = 0) | `P9Circ`, `P9CircShift` |
| | Thm `classification` | `P9Class` |
| §4 Derivations | Thm `TPQDer`, Cor. `TPdelta`, Prop. `SB`, Thm `der-classes` | `P2Der`, `P4Der`, `P8Delta` |
| | Ex. `SB`, Ex. `circ-der` | `P9Examples`, `P8CircDer` |
| §5 Automorphisms | Thm `TPQAut`, Cor. `TPAut`, Thm `aut-classes`, Remark `rem:standard` | `P2Aut`, `P4Aut`, `P4AutClasses`, `P8AutD` |
| | Example after `aut-classes`, Remark after `TPAut` | `P9Examples` |
| §6 Local maps | all 24 statements (recurrence, kernels, ann, 2loc-core, LieLocDer, LieLocAut, TPLocDer, TPLocAut, 2locder, 2locaut, Cor. `local`) | `Sequences`, `P2Local`, `P2LocAut`, `P3*`, `P6*`, `P7*` |

## Cited results (hypotheses, not axioms)

| Hypothesis | Cited result |
|---|---|
| `HDerG a b` | Thm `LieDer`: Der W(a,b) = ad W ⊕ ℂD_I ⊕ 𝒪 |
| `HQDerG a b` | Thm `LieQDer` ([kks26, Thm 23]) |
| `HWittQDer` | Thm `WittQDer` ([kks26, Thm 7]) |
| `HAutWitt` | Aut(Witt) ([bav16]) |
| `HLieDelta a b` | Cor. `LieDelta` for δ ≠ 0 |

The descriptions of `Aut W(a,b)` (`HAutG`, `AutDescr`) are derived from these hypotheses in Lean
(`autG_of_cited`, `autDescr_of_cited`). That every transposed δ-Poisson structure is one of
`·_u`, `⋆_B`, `∘_w` (Thm `TdPstructures`) is cited. Thm `classification` is proved relative to this list.

## Corrections to the paper found during the formalization

* **G1** (gap): in step (2) of the proof of Thm `LieQAut` for b = 1, a ∈ ℤ, the map 𝖠 need not
  preserve the ideal I. The step is redone via Witt parts in Lean (`bar_qaut`, `epsA_A_witt`).
* **T1** (typo): in the proof of Lemma `Rw` both sides equal −(i+a), not −m
  (`lem_Rw_example_printed_value_false`).
* **I1**: the "direct computation" in Lemma `ann` (C) for b = 2 is replaced by an argument with an
  antiderivative evaluated at the cube roots of unity (`G_diff`, `ann_C`).

No false statement was found.

## Statistics

69 modules (60 with theorems, 9 with checks), about 17 000 lines, 406 theorems in the audit.

## License

Copyright 2026 Ivan Kaygorodov, Roman Lubkov, Ilya Shiringovskiy.
Licensed under the [Apache License 2.0](LICENSE), the same license as Mathlib.
