/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryGram
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite gram_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryGram.gram_query
   digest: Exact gram_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.QueryBase

/- Actual H1 lookup cache; each of the 400 source cells is proved once. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.H1Queries

local instance : NeZero IntegerResidualGenerated.H1.dimension := ⟨by decide⟩

private def gramRow00 : Index → Int :=
  ![1679310009656325, (-414289626984900), (-414289626984900),
    (-414289626984900), (-414289626984900), (-414289626984900),
    (-414289626984900), (-414289626984900), (-414289626984900),
    (-414289626984900), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow01 : Index → Int :=
  ![(-414289626984900), 20519459803871090, 19994095438648155,
    19994095438648155, (-9773940319239420), (-9773940319239420),
    (-9773940319239420), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow02 : Index → Int :=
  ![(-414289626984900), 19994095438648155, 20519459803871090,
    19994095438648155, (-9773940319239420), (-9773940319239420),
    (-9773940319239420), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow03 : Index → Int :=
  ![(-414289626984900), 19994095438648155, 19994095438648155,
    20519459803871090, (-9773940319239420), (-9773940319239420),
    (-9773940319239420), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow04 : Index → Int :=
  ![(-414289626984900), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 20519459803871090, 19994095438648155,
    19994095438648155, (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow05 : Index → Int :=
  ![(-414289626984900), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 19994095438648155, 20519459803871090,
    19994095438648155, (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow06 : Index → Int :=
  ![(-414289626984900), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 19994095438648155, 19994095438648155,
    20519459803871090, (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow07 : Index → Int :=
  ![(-414289626984900), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 20519459803871090, 19994095438648155,
    19994095438648155, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow08 : Index → Int :=
  ![(-414289626984900), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 19994095438648155, 20519459803871090,
    19994095438648155, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow09 : Index → Int :=
  ![(-414289626984900), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), (-9773940319239420), (-9773940319239420),
    (-9773940319239420), 19994095438648155, 19994095438648155,
    20519459803871090, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def gramRow10 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 3276633601941030, (-917090404362765),
    (-917090404362765), (-917090404362765), (-917090404362765),
    (-917090404362765), (-917090404362765), (-917090404362765),
    (-917090404362765), (-917090404362765)]

private def gramRow11 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), 7703497916989410,
    7178139173426265, 7178139173426265, (-3130521629592771),
    (-3130521629592771), (-3130521629592771), (-3130521629592771),
    (-3130521629592771), (-3130521629592771)]

private def gramRow12 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), 7178139173426265,
    7703497916989410, 7178139173426265, (-3130521629592771),
    (-3130521629592771), (-3130521629592771), (-3130521629592771),
    (-3130521629592771), (-3130521629592771)]

private def gramRow13 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), 7178139173426265,
    7178139173426265, 7703497916989410, (-3130521629592771),
    (-3130521629592771), (-3130521629592771), (-3130521629592771),
    (-3130521629592771), (-3130521629592771)]

private def gramRow14 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), 7703497916989410,
    7178139173426265, 7178139173426265, (-3130521629592771),
    (-3130521629592771), (-3130521629592771)]

private def gramRow15 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), 7178139173426265,
    7703497916989410, 7178139173426265, (-3130521629592771),
    (-3130521629592771), (-3130521629592771)]

private def gramRow16 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), 7178139173426265,
    7178139173426265, 7703497916989410, (-3130521629592771),
    (-3130521629592771), (-3130521629592771)]

private def gramRow17 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), 7703497916989410,
    7178139173426265, 7178139173426265]

private def gramRow18 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), 7178139173426265,
    7703497916989410, 7178139173426265]

private def gramRow19 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-917090404362765), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), (-3130521629592771),
    (-3130521629592771), (-3130521629592771), 7178139173426265,
    7178139173426265, 7703497916989410]

def gramValues : Index → Index → Int :=
  ![gramRow00, gramRow01, gramRow02, gramRow03, gramRow04,
    gramRow05, gramRow06, gramRow07, gramRow08, gramRow09,
    gramRow10, gramRow11, gramRow12, gramRow13, gramRow14,
    gramRow15, gramRow16, gramRow17, gramRow18, gramRow19]

private theorem gram_row00_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 0 j = gramRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row01_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 1 j = gramRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row02_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 2 j = gramRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row03_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 3 j = gramRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row04_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 4 j = gramRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row05_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 5 j = gramRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row06_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 6 j = gramRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row07_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 7 j = gramRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row08_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 8 j = gramRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row09_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 9 j = gramRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row10_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 10 j = gramRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row11_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 11 j = gramRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row12_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 12 j = gramRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row13_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 13 j = gramRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row14_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 14 j = gramRow14 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row15_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 15 j = gramRow15 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row16_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 16 j = gramRow16 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row17_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 17 j = gramRow17 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row18_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 18 j = gramRow18 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

private theorem gram_row19_query (j : Index) :
    IntegerResidualGenerated.H1.gnum 19 j = gramRow19 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.gnum
    apply array_query
    decide +kernel

theorem gram_query (i j : Index) :
    IntegerResidualGenerated.H1.gnum i j = gramValues i j := by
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
  · exact gram_row18_query j
  · exact gram_row19_query j

end PauliDirectGramDraft.FiniteResidualCertificates.H1Queries
