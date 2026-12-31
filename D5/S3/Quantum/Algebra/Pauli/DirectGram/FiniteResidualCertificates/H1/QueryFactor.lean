/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryFactor
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite factor_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryFactor.factor_query
   digest: Exact factor_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.QueryBase

/- Actual H1 lookup cache; each of the 400 source cells is proved once. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.H1Queries

local instance : NeZero IntegerResidualGenerated.H1.dimension := ⟨by decide⟩

private def factorRow00 : Index → Int :=
  ![8562070, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow01 : Index → Int :=
  ![(-2141096), 30039917, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow02 : Index → Int :=
  ![(-2141096), 29299327, 6629178,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow03 : Index → Int :=
  ![(-2141096), 29299327, 3273221,
    5764723, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow04 : Index → Int :=
  ![(-2141096), (-14549929), (-1625469),
    (-946273), 26213709, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow05 : Index → Int :=
  ![(-2141096), (-14549929), (-1625469),
    (-946273), 25365022, 6616208,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow06 : Index → Int :=
  ![(-2141096), (-14549929), (-1625469),
    (-946273), 25365022, 3253672,
    5760888, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow07 : Index → Int :=
  ![(-2141096), (-14549929), (-1625469),
    (-946273), (-24884562), (-3192041),
    (-1863142), 7365914, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow08 : Index → Int :=
  ![(-2141096), (-14549929), (-1625469),
    (-946273), (-24884562), (-3192041),
    (-1863142), 4345618, 5947461,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow09 : Index → Int :=
  ![(-2141096), (-14549929), (-1625469),
    (-946273), (-24884562), (-3192041),
    (-1863142), 4345618, 2206833,
    5522878, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow10 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 11999592, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow11 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), 18122936,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow12 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), 16895376,
    6556453, 0, 0,
    0, 0, 0,
    0, 0]

private def factorRow13 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), 16895376,
    3163309, 5742870, 0,
    0, 0, 0,
    0, 0]

private def factorRow14 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), (-8274697),
    (-1549266), (-915375), 16022860,
    0, 0, 0,
    0, 0]

private def factorRow15 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), (-8274697),
    (-1549266), (-915375), 14634407,
    6524276, 0, 0,
    0, 0]

private def factorRow16 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), (-8274697),
    (-1549266), (-915375), 14634407,
    3114397, 5732949, 0,
    0, 0]

private def factorRow17 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), (-8274697),
    (-1549266), (-915375), (-13834643),
    (-2944197), (-1751168), 7321189,
    0, 0]

private def factorRow18 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), (-8274697),
    (-1549266), (-915375), (-13834643),
    (-2944197), (-1751168), 4282477,
    5938031, 0]

private def factorRow19 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-3381866), (-8274697),
    (-1549266), (-915375), (-13834643),
    (-2944197), (-1751168), 4282477,
    2191504, 5518833]

def factorValues : Index → Index → Int :=
  ![factorRow00, factorRow01, factorRow02, factorRow03, factorRow04,
    factorRow05, factorRow06, factorRow07, factorRow08, factorRow09,
    factorRow10, factorRow11, factorRow12, factorRow13, factorRow14,
    factorRow15, factorRow16, factorRow17, factorRow18, factorRow19]

private theorem factor_row00_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 0 j = factorRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row01_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 1 j = factorRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row02_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 2 j = factorRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row03_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 3 j = factorRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row04_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 4 j = factorRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row05_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 5 j = factorRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row06_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 6 j = factorRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row07_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 7 j = factorRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row08_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 8 j = factorRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row09_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 9 j = factorRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row10_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 10 j = factorRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row11_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 11 j = factorRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row12_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 12 j = factorRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row13_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 13 j = factorRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row14_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 14 j = factorRow14 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row15_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 15 j = factorRow15 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row16_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 16 j = factorRow16 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row17_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 17 j = factorRow17 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row18_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 18 j = factorRow18 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

private theorem factor_row19_query (j : Index) :
    IntegerResidualGenerated.H1.cnum 19 j = factorRow19 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.cnum
    apply array_query
    decide +kernel

theorem factor_query (i j : Index) :
    IntegerResidualGenerated.H1.cnum i j = factorValues i j := by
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
  · exact factor_row18_query j
  · exact factor_row19_query j

end PauliDirectGramDraft.FiniteResidualCertificates.H1Queries
