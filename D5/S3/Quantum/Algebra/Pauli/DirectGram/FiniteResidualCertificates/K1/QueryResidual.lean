/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/QueryResidual
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite residual_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/QueryResidual.residual_query
   digest: Exact residual_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryResidual000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryResidual020

/- Combine both complete row shards; this theorem covers all 1600 actual cells. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.K1Queries

local instance : NeZero IntegerResidualGenerated.K1.dimension := ⟨by decide⟩

def residualValues : Index → Index → Int :=
  ![residualRow00, residualRow01, residualRow02, residualRow03, residualRow04,
    residualRow05, residualRow06, residualRow07, residualRow08, residualRow09,
    residualRow10, residualRow11, residualRow12, residualRow13, residualRow14,
    residualRow15, residualRow16, residualRow17, residualRow18, residualRow19,
    residualRow20, residualRow21, residualRow22, residualRow23, residualRow24,
    residualRow25, residualRow26, residualRow27, residualRow28, residualRow29,
    residualRow30, residualRow31, residualRow32, residualRow33, residualRow34,
    residualRow35, residualRow36, residualRow37, residualRow38, residualRow39]

theorem residual_query (i j : Index) :
    IntegerResidualGenerated.K1.rnum i j = residualValues i j := by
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
  · exact residual_row20_query j
  · exact residual_row21_query j
  · exact residual_row22_query j
  · exact residual_row23_query j
  · exact residual_row24_query j
  · exact residual_row25_query j
  · exact residual_row26_query j
  · exact residual_row27_query j
  · exact residual_row28_query j
  · exact residual_row29_query j
  · exact residual_row30_query j
  · exact residual_row31_query j
  · exact residual_row32_query j
  · exact residual_row33_query j
  · exact residual_row34_query j
  · exact residual_row35_query j
  · exact residual_row36_query j
  · exact residual_row37_query j
  · exact residual_row38_query j
  · exact residual_row39_query j

end PauliDirectGramDraft.FiniteResidualCertificates.K1Queries
