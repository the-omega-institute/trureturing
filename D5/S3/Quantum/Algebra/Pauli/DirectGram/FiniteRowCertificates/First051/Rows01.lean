/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a051_c065 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/Rows01.row_a051_c065
   digest: Exact row_a051_c065 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2156 :
    checkIntSupportedRow integerGrams directData pair2156 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2156.xor, columns_query039, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2156_0303
  · exact coefficient_2156_1176
  · exact coefficient_2156_1306
  · exact coefficient_2156_1468
  · exact coefficient_2156_1513
  · exact coefficient_2156_1550
  · exact coefficient_2156_1727
  · exact coefficient_2156_2156
  · exact coefficient_2156_2206

theorem coverage_row2156 :
    checkPairCoverage directData pair2156 = true := by
  apply row_coverage_of_columns directData pair2156 columns039
    (by rw [pair_query2156.xor, columns_query039])
    ⟨7, by decide⟩
  exact pair_query2156.decode

theorem row_a051_c065 : integerRowAt 51 65 = true := by
  exact integerRowAt_of_checked 51 65 (by decide) checked_row2156

theorem coverage_a051_c065 : pairCoverageAt 51 65 = true := by
  exact pairCoverageAt_of_checked 51 65 (by decide) coverage_row2156

theorem checked_row2157 :
    checkIntSupportedRow integerGrams directData pair2157 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2157.xor, columns_query037, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2157_0304
  · exact coefficient_2157_1175
  · exact coefficient_2157_1475
  · exact coefficient_2157_1586
  · exact coefficient_2157_1720
  · exact coefficient_2157_1758
  · exact coefficient_2157_1788
  · exact coefficient_2157_2157
  · exact coefficient_2157_2217

theorem coverage_row2157 :
    checkPairCoverage directData pair2157 = true := by
  apply row_coverage_of_columns directData pair2157 columns037
    (by rw [pair_query2157.xor, columns_query037])
    ⟨7, by decide⟩
  exact pair_query2157.decode

theorem row_a051_c066 : integerRowAt 51 66 = true := by
  exact integerRowAt_of_checked 51 66 (by decide) checked_row2157

theorem coverage_a051_c066 : pairCoverageAt 51 66 = true := by
  exact pairCoverageAt_of_checked 51 66 (by decide) coverage_row2157

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
