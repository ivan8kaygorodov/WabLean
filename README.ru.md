# WabLean — формализация статьи о W(a,b) в Lean 4

[![Build and audit](https://github.com/ivan8kaygorodov/WabLean/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan8kaygorodov/WabLean/actions/workflows/ci.yml)

Формализация статьи «Transposed δ-Poisson structures on the Witt-type algebras W(a,b)»
(I. Kaygorodov, R. Lubkov, I. Shiringovskiy; файл `03-W(ab)-lastversion.tex`) в Lean 4 + Mathlib.

Модули сгруппированы по этапам работы (префиксы `P2` … `P9`). Всё собирается одной командой.
English version: [README.md](README.md).

## Сборка

Требования: [elan](https://github.com/leanprover/elan), git, около 8 ГБ на диске под кэш Mathlib.

```bash
git clone https://github.com/ivan8kaygorodov/WabLean.git && cd WabLean
lake exe cache get      # скачать готовые .olean Mathlib v4.36.0 (несколько минут)
lake build              # собрать все 69 модулей проекта
```

Версии: Lean `v4.36.0` (`lean-toolchain`), Mathlib `v4.36.0` (`lakefile.toml`, `lake-manifest.json`).

Если на Windows параллельная сборка падает с сообщением `failed to read file '….olean.private'`
(сбой чтения файла, не ошибка в коде), достаточно ещё раз запустить `lake build`: она продолжится с места остановки.

Проверено: `lake build` — `Build completed successfully (7394 jobs)`; `Audit.lean` — 401 теорема на
`[propext, Classical.choice, Quot.sound]` и 5 на меньшем наборе (результат в `axioms_audit.txt`).

## Аудит аксиом

```bash
lake env lean Audit.lean > axioms_audit.txt
```

Файл `Audit.lean` содержит 406 команд `#print axioms` для ключевых теорем всех частей.
Ожидаемый результат: каждая теорема зависит только от `[propext, Classical.choice, Quot.sound]`,
а 5 абстрактных лемм части 1 — от меньшего набора. В проекте нет `sorry`, `admit` и `axiom`:

```bash
grep -rnE "sorry|admit|^axiom" WabLean     # пусто
```

Негативные контроли (например, доказательство ложности напечатанного значения в Лемме `Rw`,
находка T1) и проверки невакуумности лежат в `WabLean/Checks/Part1.lean` … `Part9.lean`.
Они компилируются при `lake build`.

## Структура

```
WabLean/
├── lakefile.toml, lean-toolchain, lake-manifest.json
├── WabLean.lean          корневой модуль: импортирует все модули с теоремами
├── Audit.lean            единый аудит аксиом (406 × #print axioms)
└── WabLean/
    ├── Core.lean … P9CircShift.lean   60 модулей с определениями и теоремами
    ├── Checks.lean               импортирует все проверки
    └── Checks/Part1…Part9.lean   негативные контроли и #print axioms по частям
```

Цепочка импортов линейна: `Core → Structures → Twists/Sequences → P2* → P3* → P4* → P5* →
P6* → P7* → P8* → P9*`. Каждый модуль видит всё, что доказано раньше.

## Где искать утверждения статьи

| Раздел статьи | Утверждения | Модули |
|---|---|---|
| §1 Предварительные сведения | Lemma `basic` (A) | `Core` |
| | Lemma `basic` (B), (C) | `P8Basic` |
| | Lemma `Rw` | `Core` |
| | «⊇» в цитируемых `LieDer`, `half`, `WittQDer`, `LieQDer`, `TdPstructures` | `Structures` |
| | `LieDelta` при δ = 0 | `P8Delta` |
| §2 Квазиавтоморфизмы | Lemma `conj`, `qaut-suff`; Prop. `WittQAut` (⇐) | `Twists`, `P5QAutm` (`conj` (B)) |
| | Lemma `commutant` | `P4Commutant`, `P5Witt` |
| | Prop. `WittQAut` (⇒), Thm `LieQAut` (⇒, все случаи) | `P5Step1` … `P5LieQAut2` |
| | Cor. `LieAut`, `LieQAut-m` | `P5LieAut`, `P5QAutm`, `P6AutG` |
| §3 Изоморфизмы | Lemma `sigma`, `transport`, Ex. `inner` | `Core`, `Structures`, `P2Aut` |
| | Thm `iso` | `Structures` (⇐, через `sigma`, `transport`), `P5Iso` (iff) |
| | Lemma `window`, Lemma `HA` | `P4Laurent`, `P4AutClasses` |
| | Cor. `psi` | `Core` (ψ), `P8Psi` (iff) |
| §4 Дифференцирования | Thm `TPQDer` | `P2Der`, `P4Der` |
| | Cor. `TPdelta` | `P2Der`, `P4Der` (⇐), `P8Delta` (⇒) |
| | Prop. `SB`, Thm `der-classes` | `P2Der`, `P4Der` |
| | Ex. `circ-der` (условия и размерности) | `P8CircDer` |
| §5 Автоморфизмы | Thm `TPQAut`, Cor. `TPAut` | `P2Aut`, `P4Aut` |
| | Thm `aut-classes`, Remark `rem:standard` | `P4AutClasses` |
| | оценка порядка в `aut-classes` (D) | `P8AutD` |
| §6 Локальные отображения | Lemmas `recurrence`, `monomial`, `crossing`, `twopoint` | `Sequences` |
| | `Mprop`, `kernels` (A, B), `test-m`, `2locder-core-m`, `2locaut-core-m` | `P2Local`, `P2LocAut`, `P3TP` |
| | `chain`, `localinner`, `wittlocaut`; теоремы при b = −1 | `P3Local`, `P3Aut`, `P3TPAut` |
| | `separation`, `scalar`, `localinner-b`, `LieLocDer`, `LieLocAut` (все b) | `P6*` |
| | `kernels` (C, D), `ann`, `2loc-core` | `P7Ev`, `P7Ker`, `P7Ann`, `P7Core` |
| | `2locder`, `2locaut`, `TPLocDer`, `TPLocAut`, Cor. `local` | `P7TwoLoc`, `P7TP`, `P7Local` |
| §3 Классификации | Thm `iso` как классификация (изоморфизм ⟺ связь параметров действием Aut) | `P9Iso` |
| | Thm `normalB` | `P9NormalB` |
| | Thm `monomial` (A)–(D), таблица | `P9Monomial` |
| | Thm `typeIII`, Prop. `flip`, Ex. `typeIII` | `P9TypeIII`, `P9ExIII` |
| | Thm `classcirc` (A), (B)(i)–(iv); сведение к a = 0 | `P9Circ`, `P9CircShift` |
| | Thm `classification` | `P9Class` |
| §4–5 Примеры | Ex. `SB`, Example после `aut-classes`, Remark после `TPAut` | `P9Examples` |

Изоморфизм алгебр формализован как `IsoP a b m m'`: существует биективный автоморфизм `g` алгебры Ли
W(a,b) с `g(m x y) = m'(g x)(g y)`. Утверждения «изоморфны, если …» доказаны без гипотез. Утверждения
«изоморфны, только если …» используют описание Aut W(a,b) (`HAutG`, `AutDescr`); оно выведено из цитат.

## Цитируемые результаты

Результаты из [kks26], [bav16], [tan18] не доказываются, а входят в теоремы явными
гипотезами (не аксиомами):

| Гипотеза | Результат |
|---|---|
| `HDerG a b` | Thm `LieDer`: Der W(a,b) = ad W ⊕ ℂD_I ⊕ 𝒪 |
| `HQDerG a b` | Thm `LieQDer` ([kks26, Thm 23]) |
| `HWittQDer` | Thm `WittQDer` ([kks26, Thm 7]) |
| `HAutWitt` | Aut(Witt) ([bav16]) |
| `HLieDelta a b` | Cor. `LieDelta` при δ ≠ 0 |

Описания `Aut W(a,b)` (`HAutG`, `AutDescr`) в проекте выведены из этих гипотез
(`autG_of_cited`, `autDescr_of_cited`). Следствие `local` при одних цитатах: `cor_local_cited`.

## Статистика

69 модулей (60 с теоремами и 9 с проверками), около 16 900 строк, 406 теорем в аудите.
0 `sorry`. Из 65 утверждений статьи: 59 полностью в Lean, 6 цитируемых (в Lean доказано «⊇»),
0 только T1/T2. Что других структур нет (список Thm `TdPstructures`), — цитата [kks26];
классификация (Thm `classification`) доказана относительно этого списка.

## Лицензия

Copyright 2026 Ivan Kaygorodov, Roman Lubkov, Ilya Shiringovskiy.
Распространяется по лицензии [Apache License 2.0](LICENSE), как и Mathlib.
