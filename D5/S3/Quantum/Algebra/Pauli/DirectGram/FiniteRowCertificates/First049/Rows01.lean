/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a049_c062 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/Rows01.row_a049_c062
   digest: Exact row_a049_c062 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2120 :
    checkIntSupportedRow integerGrams directData pair2120 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2120.xor, columns_query205, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2120_0173
  · exact coefficient_2120_0424
  · exact coefficient_2120_0539
  · exact coefficient_2120_0598
  · exact coefficient_2120_0652
  · exact coefficient_2120_0709
  · exact coefficient_2120_0874
  · exact coefficient_2120_2120
  · exact coefficient_2120_2165

theorem coverage_row2120 :
    checkPairCoverage directData pair2120 = true := by
  apply row_coverage_of_columns directData pair2120 columns205
    (by rw [pair_query2120.xor, columns_query205])
    ⟨7, by decide⟩
  exact pair_query2120.decode

theorem row_a049_c062 : integerRowAt 49 62 = true := by
  exact integerRowAt_of_checked 49 62 (by decide) checked_row2120

theorem coverage_a049_c062 : pairCoverageAt 49 62 = true := by
  exact pairCoverageAt_of_checked 49 62 (by decide) coverage_row2120

theorem checked_row2121 :
    checkIntSupportedRow integerGrams directData pair2121 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2121.xor, columns_query201, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2121_0174
  · exact coefficient_2121_0423
  · exact coefficient_2121_0656
  · exact coefficient_2121_0765
  · exact coefficient_2121_0820
  · exact coefficient_2121_0870
  · exact coefficient_2121_0923
  · exact coefficient_2121_2121
  · exact coefficient_2121_2179

theorem coverage_row2121 :
    checkPairCoverage directData pair2121 = true := by
  apply row_coverage_of_columns directData pair2121 columns201
    (by rw [pair_query2121.xor, columns_query201])
    ⟨7, by decide⟩
  exact pair_query2121.decode

theorem row_a049_c063 : integerRowAt 49 63 = true := by
  exact integerRowAt_of_checked 49 63 (by decide) checked_row2121

theorem coverage_a049_c063 : pairCoverageAt 49 63 = true := by
  exact pairCoverageAt_of_checked 49 63 (by decide) coverage_row2121

theorem checked_row2122 :
    checkIntSupportedRow integerGrams directData pair2122 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2122.xor, columns_query139, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2122_0175
  · exact coefficient_2122_0975
  · exact coefficient_2122_1026
  · exact coefficient_2122_1072
  · exact coefficient_2122_1121
  · exact coefficient_2122_1396
  · exact coefficient_2122_1661
  · exact coefficient_2122_2122
  · exact coefficient_2122_2192

theorem coverage_row2122 :
    checkPairCoverage directData pair2122 = true := by
  apply row_coverage_of_columns directData pair2122 columns139
    (by rw [pair_query2122.xor, columns_query139])
    ⟨7, by decide⟩
  exact pair_query2122.decode

theorem row_a049_c064 : integerRowAt 49 64 = true := by
  exact integerRowAt_of_checked 49 64 (by decide) checked_row2122

theorem coverage_a049_c064 : pairCoverageAt 49 64 = true := by
  exact pairCoverageAt_of_checked 49 64 (by decide) coverage_row2122

theorem checked_row2123 :
    checkIntSupportedRow integerGrams directData pair2123 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2123.xor, columns_query171, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2123_0176
  · exact coefficient_2123_1081
  · exact coefficient_2123_1304
  · exact coefficient_2123_1348
  · exact coefficient_2123_1387
  · exact coefficient_2123_1429
  · exact coefficient_2123_1660
  · exact coefficient_2123_2123
  · exact coefficient_2123_2204

theorem coverage_row2123 :
    checkPairCoverage directData pair2123 = true := by
  apply row_coverage_of_columns directData pair2123 columns171
    (by rw [pair_query2123.xor, columns_query171])
    ⟨7, by decide⟩
  exact pair_query2123.decode

theorem row_a049_c065 : integerRowAt 49 65 = true := by
  exact integerRowAt_of_checked 49 65 (by decide) checked_row2123

theorem coverage_a049_c065 : pairCoverageAt 49 65 = true := by
  exact pairCoverageAt_of_checked 49 65 (by decide) coverage_row2123

theorem checked_row2124 :
    checkIntSupportedRow integerGrams directData pair2124 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2124.xor, columns_query169, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2124_0177
  · exact coefficient_2124_1080
  · exact coefficient_2124_1394
  · exact coefficient_2124_1584
  · exact coefficient_2124_1621
  · exact coefficient_2124_1653
  · exact coefficient_2124_1688
  · exact coefficient_2124_2124
  · exact coefficient_2124_2215

theorem coverage_row2124 :
    checkPairCoverage directData pair2124 = true := by
  apply row_coverage_of_columns directData pair2124 columns169
    (by rw [pair_query2124.xor, columns_query169])
    ⟨7, by decide⟩
  exact pair_query2124.decode

theorem row_a049_c066 : integerRowAt 49 66 = true := by
  exact integerRowAt_of_checked 49 66 (by decide) checked_row2124

theorem coverage_a049_c066 : pairCoverageAt 49 66 = true := by
  exact pairCoverageAt_of_checked 49 66 (by decide) coverage_row2124

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
