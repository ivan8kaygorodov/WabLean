/-
  WabLean — формализация статьи
  «Transposed δ-Poisson structures on the Witt-type algebras W(a,b)»
  (I. Kaygorodov, R. Lubkov, I. Shiringovskiy; файл 03-W(ab)-lastversion.tex)
  в Lean 4 + Mathlib.

  Корневой модуль: импортирует все модули с теоремами. Проверки (негативные контроли
  и `#print axioms`) — в `WabLean.Checks`; единый аудит аксиом — файл `Audit.lean`.

  Цитируемые результаты [kks26], [bav16], [tan18] входят в теоремы явными гипотезами
  (`HDerG`, `HQDerG`, `HWittQDer`, `HAutWitt`, `HLieDelta`); аксиом и `sorry` нет.
-/

-- Основа: алгебра W(a,b), стандартное произведение, σ, ψ (§1); структуры и твисты (§§1–2);
-- рекуррентные леммы §6
import WabLean.Core
import WabLean.Structures
import WabLean.Twists
import WabLean.Sequences

-- §§4–6, первые результаты: TPQDer, TPQAut, TPAut, 2-локальные для W(a,-1)
import WabLean.P2Der
import WabLean.P2Aut
import WabLean.P2Local
import WabLean.P2LocAut

-- §6, b = -1: LieLocDer, LieLocAut, TPLocDer, TPLocAut, 2-локальные для W_u
import WabLean.P3Local
import WabLean.P3TP
import WabLean.P3Aut
import WabLean.P3TPAut

-- §§4–5: Prop. SB, der-classes, aut-classes, Lemma window, Lemma commutant
import WabLean.P4Laurent
import WabLean.P4Der
import WabLean.P4Aut
import WabLean.P4AutClasses
import WabLean.P4Commutant

-- §§2–3, необходимость: Thm iso, Cor. LieQAut-m, Prop. WittQAut, Thm LieQAut, Cor. LieAut
import WabLean.P5Iso
import WabLean.P5QAutm
import WabLean.P5Witt
import WabLean.P5Step1
import WabLean.P5Step2
import WabLean.P5Mon
import WabLean.P5Step3a
import WabLean.P5LieQAut
import WabLean.P5Step3b
import WabLean.P5Step3c
import WabLean.P5LieQAut2
import WabLean.P5LieAut

-- §6 при любом b: separation, scalar, localinner-b, LieLocDer, LieLocAut; Aut W(a,b) из цитат
import WabLean.P6Base
import WabLean.P6Sep
import WabLean.P6LocB1
import WabLean.P6Seq
import WabLean.P6LocB2
import WabLean.P6LocB3
import WabLean.P6LocB4
import WabLean.P6LocDer
import WabLean.P6LocAut
import WabLean.P6AutG

-- §6 при b ≠ -1: kernels (C,D), ann, 2loc-core, 2locder, 2locaut, TPLocDer, TPLocAut, Cor. local
import WabLean.P7Ev
import WabLean.P7Ker
import WabLean.P7Ann
import WabLean.P7Core
import WabLean.P7TwoLoc
import WabLean.P7TP
import WabLean.P7Local

-- Lemma basic (B,C), Cor. LieDelta (δ = 0), Cor. TPdelta, Cor. psi, Ex. circ-der, aut-classes (D)
import WabLean.P8Basic
import WabLean.P8Delta
import WabLean.P8Psi
import WabLean.P8CircDer
import WabLean.P8AutD

-- §3, классификации: Thms normalB, monomial, typeIII, classcirc, classification; Prop. flip;
-- Ex. typeIII, Ex. SB, Example после aut-classes, Remark после TPAut
import WabLean.P9Iso
import WabLean.P9NormalB
import WabLean.P9Monomial
import WabLean.P9TypeIII
import WabLean.P9ExIII
import WabLean.P9Circ
import WabLean.P9Examples
import WabLean.P9Class
import WabLean.P9CircShift
