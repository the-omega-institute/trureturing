/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/QueryData
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite residual_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/QueryData.residual_query
   digest: Exact residual_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.K3

/- Actual K3 lookup cache. Every cached cell is tied to the original Array Int. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.K3Queries

abbrev Index := Fin 18

private theorem array_query {α : Type*} [Inhabited α]
    (xs : Array α) (i : Nat) (v : α) (h : xs.toList[i]? = some v) :
    xs[i]! = v := by
  have h' : xs[i]? = some v := by
    simpa only [Array.getElem?_toList] using h
  rw [getElem!_def, h']

local instance : NeZero IntegerResidualGenerated.K3.dimension := ⟨by decide⟩

private def gramRow00 : Index → Int :=
  ![80704015675273563650, 690814564936770890, (-38762451985540257345),
    0, 0, 0,
    0, 690814564936770890, (-38762451985540257345),
    0, 0, (-1583072578358187840),
    0, 0, 0,
    0, 0, 0]

private def gramRow01 : Index → Int :=
  ![690814564936770890, 80704015675273563650, (-38762451985540257345),
    0, 0, 0,
    0, 690814564936770890, (-1583072578358187840),
    0, 0, (-38762451985540257345),
    0, 0, 0,
    0, 0, 0]

private def gramRow02 : Index → Int :=
  ![(-38762451985540257345), (-38762451985540257345), 80694524633339493800,
    0, 0, 0,
    0, (-1583072578358187840), 695560075436014250,
    0, 0, 695560075436014250,
    0, 0, 0,
    0, 0, 0]

private def gramRow03 : Index → Int :=
  ![0, 0, 0,
    76282493131280128385, (-73202956415625489285), 29059881257796862770,
    (-29059881257796862770), 0, 0,
    (-29585357111713201799), 29483489487365145540, 0,
    (-14788253610812940720), 14788253610812940720, (-14788253610812940720),
    29059881257796862770, 14788253610812940720, (-29059881257796862770)]

private def gramRow04 : Index → Int :=
  ![0, 0, 0,
    (-73202956415625489285), 76282493131280128385, (-29059881257796862770),
    29059881257796862770, 0, 0,
    29483489487365145540, (-29585357111713201799), 0,
    14788253610812940720, (-14788253610812940720), 14788253610812940720,
    (-29059881257796862770), (-14788253610812940720), 29059881257796862770]

private def gramRow05 : Index → Int :=
  ![0, 0, 0,
    29059881257796862770, (-29059881257796862770), 76282493131280128385,
    (-73202956415625489285), 0, 0,
    (-14788253610812940720), 14788253610812940720, 0,
    (-29585357111713201799), 29483489487365145540, 29059881257796862770,
    (-14788253610812940720), (-29059881257796862770), 14788253610812940720]

private def gramRow06 : Index → Int :=
  ![0, 0, 0,
    (-29059881257796862770), 29059881257796862770, (-73202956415625489285),
    76282493131280128385, 0, 0,
    14788253610812940720, (-14788253610812940720), 0,
    29483489487365145540, (-29585357111713201799), (-29059881257796862770),
    14788253610812940720, 29059881257796862770, (-14788253610812940720)]

private def gramRow07 : Index → Int :=
  ![690814564936770890, 690814564936770890, (-1583072578358187840),
    0, 0, 0,
    0, 80704015675273563650, (-38762451985540257345),
    0, 0, (-38762451985540257345),
    0, 0, 0,
    0, 0, 0]

private def gramRow08 : Index → Int :=
  ![(-38762451985540257345), (-1583072578358187840), 695560075436014250,
    0, 0, 0,
    0, (-38762451985540257345), 80694524633339493800,
    0, 0, 695560075436014250,
    0, 0, 0,
    0, 0, 0]

private def gramRow09 : Index → Int :=
  ![0, 0, 0,
    (-29585357111713201799), 29483489487365145540, (-14788253610812940720),
    14788253610812940720, 0, 0,
    76282493131280128385, (-73202956415625489285), 0,
    29059881257796862770, (-29059881257796862770), 29059881257796862770,
    (-14788253610812940720), (-29059881257796862770), 14788253610812940720]

private def gramRow10 : Index → Int :=
  ![0, 0, 0,
    29483489487365145540, (-29585357111713201799), 14788253610812940720,
    (-14788253610812940720), 0, 0,
    (-73202956415625489285), 76282493131280128385, 0,
    (-29059881257796862770), 29059881257796862770, (-29059881257796862770),
    14788253610812940720, 29059881257796862770, (-14788253610812940720)]

private def gramRow11 : Index → Int :=
  ![(-1583072578358187840), (-38762451985540257345), 695560075436014250,
    0, 0, 0,
    0, (-38762451985540257345), 695560075436014250,
    0, 0, 80694524633339493800,
    0, 0, 0,
    0, 0, 0]

private def gramRow12 : Index → Int :=
  ![0, 0, 0,
    (-14788253610812940720), 14788253610812940720, (-29585357111713201799),
    29483489487365145540, 0, 0,
    29059881257796862770, (-29059881257796862770), 0,
    76282493131280128385, (-73202956415625489285), (-14788253610812940720),
    29059881257796862770, 14788253610812940720, (-29059881257796862770)]

private def gramRow13 : Index → Int :=
  ![0, 0, 0,
    14788253610812940720, (-14788253610812940720), 29483489487365145540,
    (-29585357111713201799), 0, 0,
    (-29059881257796862770), 29059881257796862770, 0,
    (-73202956415625489285), 76282493131280128385, 14788253610812940720,
    (-29059881257796862770), (-14788253610812940720), 29059881257796862770]

private def gramRow14 : Index → Int :=
  ![0, 0, 0,
    (-14788253610812940720), 14788253610812940720, 29059881257796862770,
    (-29059881257796862770), 0, 0,
    29059881257796862770, (-29059881257796862770), 0,
    (-14788253610812940720), 14788253610812940720, 76282493131280128385,
    (-29585357111713201799), (-73202956415625489285), 29483489487365145540]

private def gramRow15 : Index → Int :=
  ![0, 0, 0,
    29059881257796862770, (-29059881257796862770), (-14788253610812940720),
    14788253610812940720, 0, 0,
    (-14788253610812940720), 14788253610812940720, 0,
    29059881257796862770, (-29059881257796862770), (-29585357111713201799),
    76282493131280128385, 29483489487365145540, (-73202956415625489285)]

private def gramRow16 : Index → Int :=
  ![0, 0, 0,
    14788253610812940720, (-14788253610812940720), (-29059881257796862770),
    29059881257796862770, 0, 0,
    (-29059881257796862770), 29059881257796862770, 0,
    14788253610812940720, (-14788253610812940720), (-73202956415625489285),
    29483489487365145540, 76282493131280128385, (-29585357111713201799)]

private def gramRow17 : Index → Int :=
  ![0, 0, 0,
    (-29059881257796862770), 29059881257796862770, 14788253610812940720,
    (-14788253610812940720), 0, 0,
    14788253610812940720, (-14788253610812940720), 0,
    (-29059881257796862770), 29059881257796862770, 29483489487365145540,
    (-73202956415625489285), (-29585357111713201799), 76282493131280128385]

def gramValues : Index → Index → Int :=
  ![gramRow00, gramRow01, gramRow02, gramRow03, gramRow04,
    gramRow05, gramRow06, gramRow07, gramRow08, gramRow09,
    gramRow10, gramRow11, gramRow12, gramRow13, gramRow14,
    gramRow15, gramRow16, gramRow17]

private theorem gram_row00_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 0 j = gramRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row01_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 1 j = gramRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row02_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 2 j = gramRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row03_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 3 j = gramRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row04_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 4 j = gramRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row05_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 5 j = gramRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row06_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 6 j = gramRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row07_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 7 j = gramRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row08_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 8 j = gramRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row09_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 9 j = gramRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row10_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 10 j = gramRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row11_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 11 j = gramRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row12_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 12 j = gramRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row13_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 13 j = gramRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row14_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 14 j = gramRow14 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row15_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 15 j = gramRow15 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row16_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 16 j = gramRow16 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row17_query (j : Index) :
    IntegerResidualGenerated.K3.gnum 17 j = gramRow17 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

theorem gram_query (i j : Index) :
    IntegerResidualGenerated.K3.gnum i j = gramValues i j := by
  fin_cases i
  · exact gram_row00_query j
  · exact gram_row01_query j
  · exact gram_row02_query j
  · exact gram_row03_query j
  · exact gram_row04_query j
  · exact gram_row05_query j
  · exact gram_row06_query j
  · exact gram_row07_query j
  · exact gram_row08_query j
  · exact gram_row09_query j
  · exact gram_row10_query j
  · exact gram_row11_query j
  · exact gram_row12_query j
  · exact gram_row13_query j
  · exact gram_row14_query j
  · exact gram_row15_query j
  · exact gram_row16_query j
  · exact gram_row17_query j

private def factorRow00 : Index → Int :=
  ![16432617, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow01 : Index → Int :=
  ![141182, 16432010, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow02 : Index → Int :=
  ![(-7921878), (-7854107), 12064654,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow03 : Index → Int :=
  ![0, 0, 0,
    15974415, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow04 : Index → Int :=
  ![0, 0, 0,
    (-15389599), 4282780, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow05 : Index → Int :=
  ![0, 0, 0,
    6109315, (-834232), 14736427,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow06 : Index → Int :=
  ![0, 0, 0,
    (-6109315), 834232, (-14102480),
    4275784, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow07 : Index → Int :=
  ![141182, 139974, (-256840),
    0, 0, 0,
    0, 16429407, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow08 : Index → Int :=
  ![(-7921878), (-255481), (-5174355),
    0, 0, 0,
    0, (-7934065), 10837631,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow09 : Index → Int :=
  ![0, 0, 0,
    (-6219787), 769437, (-748034),
    110907, 0, 0,
    14674206, 0, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow10 : Index → Int :=
  ![0, 0, 0,
    6198371, (-926272), 748034,
    (-110907), 0, 0,
    (-14038425), 4272580, 0,
    0, 0, 0,
    0, 0, 0]

private def factorRow11 : Index → Int :=
  ![(-323532), (-7919391), (-5174355),
    0, 0, 0,
    0, (-7934065), (-8486510),
    0, 0, 6740430,
    0, 0, 0,
    0, 0, 0]

private def factorRow12 : Index → Int :=
  ![0, 0, 0,
    (-3108963), 424531, (-5429380),
    724974, 0, 0,
    5028363, (-748245), 0,
    13765464, 0, 0,
    0, 0, 0]

private def factorRow13 : Index → Int :=
  ![0, 0, 0,
    3108963, (-424531), 5406165,
    (-881552), 0, 0,
    (-5028363), 748245, 0,
    (-13087712), 4266124, 0,
    0, 0, 0]

private def factorRow14 : Index → Int :=
  ![0, 0, 0,
    (-3108963), 424531, 7935473,
    (-1176548), 0, 0,
    5724023, (-851763), 0,
    (-3268460), 519255, 11684934,
    0, 0, 0]

private def factorRow15 : Index → Int :=
  ![0, 0, 0,
    6109315, (-834232), (-5950122),
    882191, 0, 0,
    (-1061187), 157910, 0,
    6498122, (-1032347), (-322725),
    11680476, 0, 0]

private def factorRow16 : Index → Int :=
  ![0, 0, 0,
    3108963, (-424531), (-7935473),
    1176548, 0, 0,
    (-5724023), 851763, 0,
    3268460, (-519255), (-10885434),
    (-7199), 4247936, 0]

private def factorRow17 : Index → Int :=
  ![0, 0, 0,
    (-6109315), 834232, 5950122,
    (-882191), 0, 0,
    1061187, (-157910), 0,
    (-6498122), 1032347, 293448,
    (-10881480), (-154205), 4245136]

def factorValues : Index → Index → Int :=
  ![factorRow00, factorRow01, factorRow02, factorRow03, factorRow04,
    factorRow05, factorRow06, factorRow07, factorRow08, factorRow09,
    factorRow10, factorRow11, factorRow12, factorRow13, factorRow14,
    factorRow15, factorRow16, factorRow17]

private theorem factor_row00_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 0 j = factorRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row01_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 1 j = factorRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row02_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 2 j = factorRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row03_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 3 j = factorRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row04_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 4 j = factorRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row05_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 5 j = factorRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row06_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 6 j = factorRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row07_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 7 j = factorRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row08_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 8 j = factorRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row09_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 9 j = factorRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row10_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 10 j = factorRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row11_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 11 j = factorRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row12_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 12 j = factorRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row13_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 13 j = factorRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row14_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 14 j = factorRow14 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row15_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 15 j = factorRow15 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row16_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 16 j = factorRow16 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row17_query (j : Index) :
    IntegerResidualGenerated.K3.cnum 17 j = factorRow17 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

theorem factor_query (i j : Index) :
    IntegerResidualGenerated.K3.cnum i j = factorValues i j := by
  fin_cases i
  · exact factor_row00_query j
  · exact factor_row01_query j
  · exact factor_row02_query j
  · exact factor_row03_query j
  · exact factor_row04_query j
  · exact factor_row05_query j
  · exact factor_row06_query j
  · exact factor_row07_query j
  · exact factor_row08_query j
  · exact factor_row09_query j
  · exact factor_row10_query j
  · exact factor_row11_query j
  · exact factor_row12_query j
  · exact factor_row13_query j
  · exact factor_row14_query j
  · exact factor_row15_query j
  · exact factor_row16_query j
  · exact factor_row17_query j

private def residualRow00 : Index → Int :=
  ![148881831079030307797, (-739629241273538), (-260887148166498),
    0, 0, 0,
    0, (-739629241273538), (-260887148166498),
    0, 0, (-907860729202812),
    0, 0, 0,
    0, 0, 0]

private def residualRow01 : Index → Int :=
  ![(-739629241273538), 148884283407187218352, 371888260263282,
    0, 0, 0,
    0, (-261947187583928), 1397355266838762,
    0, 0, 22885854762918,
    0, 0, 0,
    0, 0, 0]

private def residualRow02 : Index → Int :=
  ![(-260887148166498), 371888260263282, 148882343735841254077,
    0, 0, 0,
    0, (-67692195796302), (-244650383418287),
    0, 0, (-120270488600801),
    0, 0, 0,
    0, 0, 0]

private def residualRow03 : Index → Int :=
  ![0, 0, 0,
    148885635059758637425, (-170282247294705), 63399900175425,
    (-63399900175425), 0, 0,
    400795726396835, 9140370183945, 0,
    (-359097185262585), 359097185262585, (-359097185262585),
    63399900175425, 359097185262585, (-63399900175425)]

private def residualRow04 : Index → Int :=
  ![0, 0, 0,
    (-170282247294705), 148881568014756480673, 973412374778415,
    (-973412374778415), 0, 0,
    (-960434362535571), 1084138497506603, 0,
    125294820237741, (-125294820237741), 125294820237741,
    973412374778415, (-125294820237741), (-973412374778415)]

private def residualRow05 : Index → Int :=
  ![0, 0, 0,
    63399900175425, 973412374778415, 148882816227056082094,
    (-359598839865657), 0, 0,
    1164897692624589, (-1118100653849949), 0,
    (-356843447988181), 481096813921416, 991880276024682,
    (-282660433840785), (-991880276024682), 282660433840785]

private def residualRow06 : Index → Int :=
  ![0, 0, 0,
    (-63399900175425), (-973412374778415), (-359598839865657),
    148884269518832204665, 0, 0,
    (-1234260992429619), 1187463953654979, 0,
    597291246805869, (-699169920621865), (-1615448584445355),
    852703810304115, 1615448584445355, (-852703810304115)]

private def residualRow07 : Index → Int :=
  ![(-739629241273538), (-261947187583928), (-67692195796302),
    0, 0, 0,
    0, 148881121447019192077, 21071114671215,
    0, 0, (-209196757796649),
    0, 0, 0,
    0, 0, 0]

private def residualRow08 : Index → Int :=
  ![(-260887148166498), 1397355266838762, (-244650383418287),
    0, 0, 0,
    0, 21071114671215, 148885259378503381888,
    0, 0, 2020100883765811,
    0, 0, 0,
    0, 0, 0]

private def residualRow09 : Index → Int :=
  ![0, 0, 0,
    400795726396835, (-960434362535571), 1164897692624589,
    (-1234260992429619), 0, 0,
    148881765824553028267, 1288717421652192, 0,
    (-587119286200788), 585174273110460, (-824812272939996),
    195758741695902, 824812272939996, (-195758741695902)]

private def residualRow10 : Index → Int :=
  ![0, 0, 0,
    9140370183945, 1084138497506603, (-1118100653849949),
    1187463953654979, 0, 0,
    1288717421652192, 148882680582790061215, 0,
    398539666593486, (-396594653503158), 863425785266154,
    (-234681782666793), (-863425785266154), 234681782666793]

private def residualRow11 : Index → Int :=
  ![(-907860729202812), 22885854762918, (-120270488600801),
    0, 0, 0,
    0, (-209196757796649), 2020100883765811,
    0, 0, 148884060792623201815,
    0, 0, 0,
    0, 0, 0]

private def residualRow12 : Index → Int :=
  ![0, 0, 0,
    (-359097185262585), 125294820237741, (-356843447988181),
    597291246805869, 0, 0,
    (-587119286200788), 398539666593486, 0,
    148885400825780557708, (-732874752653820), (-654679472738214),
    1588724158182282, 654679472738214, (-1588724158182282)]

private def residualRow13 : Index → Int :=
  ![0, 0, 0,
    359097185262585, (-125294820237741), 481096813921416,
    (-699169920621865), 0, 0,
    585174273110460, (-396594653503158), 0,
    (-732874752653820), 148882468733881881229, 588761484317391,
    (-881311701196278), (-588761484317391), 881311701196278]

private def residualRow14 : Index → Int :=
  ![0, 0, 0,
    (-359097185262585), 125294820237741, 991880276024682,
    (-1615448584445355), 0, 0,
    (-824812272939996), 863425785266154, 0,
    (-654679472738214), 588761484317391, 148882885656757895566,
    (-1146148936228681), 904128601663434, 326468422123767]

private def residualRow15 : Index → Int :=
  ![0, 0, 0,
    63399900175425, 973412374778415, (-282660433840785),
    852703810304115, 0, 0,
    195758741695902, (-234681782666793), 0,
    1588724158182282, (-881311701196278), (-1146148936228681),
    148884850927671718321, 1304856755954829, (-657507579771588)]

private def residualRow16 : Index → Int :=
  ![0, 0, 0,
    359097185262585, (-125294820237741), (-991880276024682),
    1615448584445355, 0, 0,
    824812272939996, (-863425785266154), 0,
    654679472738214, (-588761484317391), 904128601663434,
    1304856755954829, 148882458406434083947, (-296375635179547)]

private def residualRow17 : Index → Int :=
  ![0, 0, 0,
    (-63399900175425), (-973412374778415), 282660433840785,
    (-852703810304115), 0, 0,
    (-195758741695902), 234681782666793, 0,
    (-1588724158182282), 881311701196278, 326468422123767,
    (-657507579771588), (-296375635179547), 148883876124748576273]

def residualValues : Index → Index → Int :=
  ![residualRow00, residualRow01, residualRow02, residualRow03, residualRow04,
    residualRow05, residualRow06, residualRow07, residualRow08, residualRow09,
    residualRow10, residualRow11, residualRow12, residualRow13, residualRow14,
    residualRow15, residualRow16, residualRow17]

private theorem residual_row00_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 0 j = residualRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row01_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 1 j = residualRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row02_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 2 j = residualRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row03_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 3 j = residualRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row04_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 4 j = residualRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row05_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 5 j = residualRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row06_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 6 j = residualRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row07_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 7 j = residualRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row08_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 8 j = residualRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row09_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 9 j = residualRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row10_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 10 j = residualRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row11_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 11 j = residualRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row12_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 12 j = residualRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row13_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 13 j = residualRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row14_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 14 j = residualRow14 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row15_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 15 j = residualRow15 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row16_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 16 j = residualRow16 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row17_query (j : Index) :
    IntegerResidualGenerated.K3.rnum 17 j = residualRow17 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

theorem residual_query (i j : Index) :
    IntegerResidualGenerated.K3.rnum i j = residualValues i j := by
  fin_cases i
  · exact residual_row00_query j
  · exact residual_row01_query j
  · exact residual_row02_query j
  · exact residual_row03_query j
  · exact residual_row04_query j
  · exact residual_row05_query j
  · exact residual_row06_query j
  · exact residual_row07_query j
  · exact residual_row08_query j
  · exact residual_row09_query j
  · exact residual_row10_query j
  · exact residual_row11_query j
  · exact residual_row12_query j
  · exact residual_row13_query j
  · exact residual_row14_query j
  · exact residual_row15_query j
  · exact residual_row16_query j
  · exact residual_row17_query j

end PauliDirectGramDraft.FiniteResidualCertificates.K3Queries
