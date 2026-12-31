/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryResidual
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite residual_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryResidual.residual_query
   digest: Exact residual_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.QueryBase

/- Actual H1 lookup cache; each of the 400 source cells is proved once. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.H1Queries

local instance : NeZero IntegerResidualGenerated.H1.dimension := ⟨by decide⟩

private def residualRow00 : Index → Int :=
  ![22598954020269900, 73330343280, 73330343280,
    73330343280, 73330343280, 73330343280,
    73330343280, 73330343280, 73330343280,
    73330343280, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow01 : Index → Int :=
  ![73330343280, 22598321649365105, (-166674422925),
    (-166674422925), (-109583154477), (-109583154477),
    (-109583154477), (-109583154477), (-109583154477),
    (-109583154477), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow02 : Index → Int :=
  ![73330343280, (-166674422925), 22599446136644429,
    374359015683, (-303564563649), (-303564563649),
    (-303564563649), (-303564563649), (-303564563649),
    (-303564563649), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow03 : Index → Int :=
  ![73330343280, (-166674422925), 374359015683,
    22599309957646715, (-356479082595), (-356479082595),
    (-356479082595), (-356479082595), (-356479082595),
    (-356479082595), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow04 : Index → Int :=
  ![73330343280, (-109583154477), (-303564563649),
    (-356479082595), 22599629333200628, 506408091345,
    506408091345, (-304408365111), (-304408365111),
    (-304408365111), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow05 : Index → Int :=
  ![73330343280, (-109583154477), (-303564563649),
    (-356479082595), 506408091345, 22599407341709495,
    364268019807, (-238183487145), (-238183487145),
    (-238183487145), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow06 : Index → Int :=
  ![73330343280, (-109583154477), (-303564563649),
    (-356479082595), 506408091345, 364268019807,
    22599322982715959, (-246903989265), (-246903989265),
    (-246903989265), 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow07 : Index → Int :=
  ![73330343280, (-109583154477), (-303564563649),
    (-356479082595), (-304408365111), (-238183487145),
    (-246903989265), 22599644962578632, 669845347488,
    669845347488, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow08 : Index → Int :=
  ![73330343280, (-109583154477), (-303564563649),
    (-356479082595), (-304408365111), (-238183487145),
    (-246903989265), 669845347488, 22599665458764281,
    657685164573, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow09 : Index → Int :=
  ![73330343280, (-109583154477), (-303564563649),
    (-356479082595), (-304408365111), (-238183487145),
    (-246903989265), 669845347488, 657685164573,
    22599644074415333, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0]

private def residualRow10 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 22598887587110064, (-109684976472),
    (-109684976472), (-109684976472), (-109684976472),
    (-109684976472), (-109684976472), (-109684976472),
    (-109684976472), (-109684976472)]

private def residualRow11 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), 22598906829936852,
    (-79979308308), (-79979308308), 20711374164,
    20711374164, 20711374164, 20711374164,
    20711374164, 20711374164]

private def residualRow12 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), (-79979308308),
    22598977734547941, (-57841712091), 80919132786,
    80919132786, 80919132786, 80919132786,
    80919132786, 80919132786]

private def residualRow13 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), (-79979308308),
    (-57841712091), 22598893549385913, 12985318440,
    12985318440, 12985318440, 12985318440,
    12985318440, 12985318440]

private def residualRow14 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), 20711374164,
    80919132786, 12985318440, 22599352240543146,
    291293470566, 291293470566, (-51212248434),
    (-51212248434), (-51212248434)]

private def residualRow15 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), 20711374164,
    80919132786, 12985318440, 291293470566,
    22599284754844371, 307130827167, (-384995727),
    (-384995727), (-384995727)]

private def residualRow16 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), 20711374164,
    80919132786, 12985318440, 291293470566,
    307130827167, 22599384506062005, 29270971404,
    29270971404, 29270971404]

private def residualRow17 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), 20711374164,
    80919132786, 12985318440, (-51212248434),
    (-384995727), 29270971404, 22599395842985949,
    263324609181, 263324609181]

private def residualRow18 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), 20711374164,
    80919132786, 12985318440, (-51212248434),
    (-384995727), 29270971404, 263324609181,
    22599101179845318, 163007648181]

private def residualRow19 : Index → Int :=
  ![0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, (-109684976472), 20711374164,
    80919132786, 12985318440, (-51212248434),
    (-384995727), 29270971404, 263324609181,
    163007648181, 22599207238217862]

def residualValues : Index → Index → Int :=
  ![residualRow00, residualRow01, residualRow02, residualRow03, residualRow04,
    residualRow05, residualRow06, residualRow07, residualRow08, residualRow09,
    residualRow10, residualRow11, residualRow12, residualRow13, residualRow14,
    residualRow15, residualRow16, residualRow17, residualRow18, residualRow19]

private theorem residual_row00_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 0 j = residualRow00 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row01_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 1 j = residualRow01 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row02_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 2 j = residualRow02 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row03_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 3 j = residualRow03 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row04_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 4 j = residualRow04 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row05_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 5 j = residualRow05 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row06_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 6 j = residualRow06 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row07_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 7 j = residualRow07 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row08_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 8 j = residualRow08 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row09_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 9 j = residualRow09 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row10_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 10 j = residualRow10 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row11_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 11 j = residualRow11 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row12_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 12 j = residualRow12 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row13_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 13 j = residualRow13 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row14_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 14 j = residualRow14 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row15_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 15 j = residualRow15 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row16_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 16 j = residualRow16 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row17_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 17 j = residualRow17 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row18_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 18 j = residualRow18 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

private theorem residual_row19_query (j : Index) :
    IntegerResidualGenerated.H1.rnum 19 j = residualRow19 j := by
  fin_cases j
  all_goals
    unfold IntegerResidualBlock.rnum
    apply array_query
    decide +kernel

theorem residual_query (i j : Index) :
    IntegerResidualGenerated.H1.rnum i j = residualValues i j := by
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
  · exact residual_row18_query j
  · exact residual_row19_query j

end PauliDirectGramDraft.FiniteResidualCertificates.H1Queries
