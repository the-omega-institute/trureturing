/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/QueryGram
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite gram_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/QueryGram.gram_query
   digest: Exact gram_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryGram000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryGram020

/- Combine both complete row shards; this theorem covers all 1600 actual cells. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.K1Queries

local instance : NeZero IntegerResidualGenerated.K1.dimension := ⟨by decide⟩

def gramValues : Index → Index → Int :=
  ![gramRow00, gramRow01, gramRow02, gramRow03, gramRow04,
    gramRow05, gramRow06, gramRow07, gramRow08, gramRow09,
    gramRow10, gramRow11, gramRow12, gramRow13, gramRow14,
    gramRow15, gramRow16, gramRow17, gramRow18, gramRow19,
    gramRow20, gramRow21, gramRow22, gramRow23, gramRow24,
    gramRow25, gramRow26, gramRow27, gramRow28, gramRow29,
    gramRow30, gramRow31, gramRow32, gramRow33, gramRow34,
    gramRow35, gramRow36, gramRow37, gramRow38, gramRow39]

theorem gram_query (i j : Index) :
    IntegerResidualGenerated.K1.gnum i j = gramValues i j := by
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
  · exact gram_row20_query j
  · exact gram_row21_query j
  · exact gram_row22_query j
  · exact gram_row23_query j
  · exact gram_row24_query j
  · exact gram_row25_query j
  · exact gram_row26_query j
  · exact gram_row27_query j
  · exact gram_row28_query j
  · exact gram_row29_query j
  · exact gram_row30_query j
  · exact gram_row31_query j
  · exact gram_row32_query j
  · exact gram_row33_query j
  · exact gram_row34_query j
  · exact gram_row35_query j
  · exact gram_row36_query j
  · exact gram_row37_query j
  · exact gram_row38_query j
  · exact gram_row39_query j

end PauliDirectGramDraft.FiniteResidualCertificates.K1Queries
