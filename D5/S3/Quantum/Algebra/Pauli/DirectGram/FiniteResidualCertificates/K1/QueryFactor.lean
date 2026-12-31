/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/QueryFactor
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite factor_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/QueryFactor.factor_query
   digest: Exact factor_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryFactor000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryFactor020

/- Combine both complete row shards; this theorem covers all 1600 actual cells. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.K1Queries

local instance : NeZero IntegerResidualGenerated.K1.dimension := ⟨by decide⟩

def factorValues : Index → Index → Int :=
  ![factorRow00, factorRow01, factorRow02, factorRow03, factorRow04,
    factorRow05, factorRow06, factorRow07, factorRow08, factorRow09,
    factorRow10, factorRow11, factorRow12, factorRow13, factorRow14,
    factorRow15, factorRow16, factorRow17, factorRow18, factorRow19,
    factorRow20, factorRow21, factorRow22, factorRow23, factorRow24,
    factorRow25, factorRow26, factorRow27, factorRow28, factorRow29,
    factorRow30, factorRow31, factorRow32, factorRow33, factorRow34,
    factorRow35, factorRow36, factorRow37, factorRow38, factorRow39]

theorem factor_query (i j : Index) :
    IntegerResidualGenerated.K1.cnum i j = factorValues i j := by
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
  · exact factor_row20_query j
  · exact factor_row21_query j
  · exact factor_row22_query j
  · exact factor_row23_query j
  · exact factor_row24_query j
  · exact factor_row25_query j
  · exact factor_row26_query j
  · exact factor_row27_query j
  · exact factor_row28_query j
  · exact factor_row29_query j
  · exact factor_row30_query j
  · exact factor_row31_query j
  · exact factor_row32_query j
  · exact factor_row33_query j
  · exact factor_row34_query j
  · exact factor_row35_query j
  · exact factor_row36_query j
  · exact factor_row37_query j
  · exact factor_row38_query j
  · exact factor_row39_query j

end PauliDirectGramDraft.FiniteResidualCertificates.K1Queries
