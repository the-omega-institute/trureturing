/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a048_c061 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/Rows01.row_a048_c061
   digest: Exact row_a048_c061 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2101 :
    checkIntSupportedRow integerGrams directData pair2101 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2101.xor, columns_query013, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2101_0107
  · exact coefficient_2101_0296
  · exact coefficient_2101_0357
  · exact coefficient_2101_0421
  · exact coefficient_2101_0480
  · exact coefficient_2101_0601
  · exact coefficient_2101_0822
  · exact coefficient_2101_2101
  · exact coefficient_2101_2149

theorem coverage_row2101 :
    checkPairCoverage directData pair2101 = true := by
  apply row_coverage_of_columns directData pair2101 columns013
    (by rw [pair_query2101.xor, columns_query013])
    ⟨7, by decide⟩
  exact pair_query2101.decode

theorem row_a048_c061 : integerRowAt 48 61 = true := by
  exact integerRowAt_of_checked 48 61 (by decide) checked_row2101

theorem coverage_a048_c061 : pairCoverageAt 48 61 = true := by
  exact pairCoverageAt_of_checked 48 61 (by decide) coverage_row2101

theorem checked_row2102 :
    checkIntSupportedRow integerGrams directData pair2102 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2102.xor, columns_query077, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2102_0108
  · exact coefficient_2102_0363
  · exact coefficient_2102_0538
  · exact coefficient_2102_0595
  · exact coefficient_2102_0655
  · exact coefficient_2102_0710
  · exact coefficient_2102_0821
  · exact coefficient_2102_2102
  · exact coefficient_2102_2164

theorem coverage_row2102 :
    checkPairCoverage directData pair2102 = true := by
  apply row_coverage_of_columns directData pair2102 columns077
    (by rw [pair_query2102.xor, columns_query077])
    ⟨7, by decide⟩
  exact pair_query2102.decode

theorem row_a048_c062 : integerRowAt 48 62 = true := by
  exact integerRowAt_of_checked 48 62 (by decide) checked_row2102

theorem coverage_a048_c062 : pairCoverageAt 48 62 = true := by
  exact pairCoverageAt_of_checked 48 62 (by decide) coverage_row2102

theorem checked_row2103 :
    checkIntSupportedRow integerGrams directData pair2103 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2103.xor, columns_query073, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2103_0109
  · exact coefficient_2103_0362
  · exact coefficient_2103_0599
  · exact coefficient_2103_0764
  · exact coefficient_2103_0817
  · exact coefficient_2103_0873
  · exact coefficient_2103_0924
  · exact coefficient_2103_2103
  · exact coefficient_2103_2178

theorem coverage_row2103 :
    checkPairCoverage directData pair2103 = true := by
  apply row_coverage_of_columns directData pair2103 columns073
    (by rw [pair_query2103.xor, columns_query073])
    ⟨7, by decide⟩
  exact pair_query2103.decode

theorem row_a048_c063 : integerRowAt 48 63 = true := by
  exact integerRowAt_of_checked 48 63 (by decide) checked_row2103

theorem coverage_a048_c063 : pairCoverageAt 48 63 = true := by
  exact pairCoverageAt_of_checked 48 63 (by decide) coverage_row2103

theorem checked_row2104 :
    checkIntSupportedRow integerGrams directData pair2104 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2104.xor, columns_query011, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2104_0110
  · exact coefficient_2104_0974
  · exact coefficient_2104_1023
  · exact coefficient_2104_1075
  · exact coefficient_2104_1122
  · exact coefficient_2104_1354
  · exact coefficient_2104_1626
  · exact coefficient_2104_2104
  · exact coefficient_2104_2191

theorem coverage_row2104 :
    checkPairCoverage directData pair2104 = true := by
  apply row_coverage_of_columns directData pair2104 columns011
    (by rw [pair_query2104.xor, columns_query011])
    ⟨7, by decide⟩
  exact pair_query2104.decode

theorem row_a048_c064 : integerRowAt 48 64 = true := by
  exact integerRowAt_of_checked 48 64 (by decide) checked_row2104

theorem coverage_a048_c064 : pairCoverageAt 48 64 = true := by
  exact pairCoverageAt_of_checked 48 64 (by decide) coverage_row2104

theorem checked_row2105 :
    checkIntSupportedRow integerGrams directData pair2105 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2105.xor, columns_query043, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2105_0111
  · exact coefficient_2105_1032
  · exact coefficient_2105_1303
  · exact coefficient_2105_1345
  · exact coefficient_2105_1390
  · exact coefficient_2105_1430
  · exact coefficient_2105_1625
  · exact coefficient_2105_2105
  · exact coefficient_2105_2203

theorem coverage_row2105 :
    checkPairCoverage directData pair2105 = true := by
  apply row_coverage_of_columns directData pair2105 columns043
    (by rw [pair_query2105.xor, columns_query043])
    ⟨7, by decide⟩
  exact pair_query2105.decode

theorem row_a048_c065 : integerRowAt 48 65 = true := by
  exact integerRowAt_of_checked 48 65 (by decide) checked_row2105

theorem coverage_a048_c065 : pairCoverageAt 48 65 = true := by
  exact pairCoverageAt_of_checked 48 65 (by decide) coverage_row2105

theorem checked_row2106 :
    checkIntSupportedRow integerGrams directData pair2106 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2106.xor, columns_query041, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2106_0112
  · exact coefficient_2106_1031
  · exact coefficient_2106_1352
  · exact coefficient_2106_1583
  · exact coefficient_2106_1618
  · exact coefficient_2106_1656
  · exact coefficient_2106_1689
  · exact coefficient_2106_2106
  · exact coefficient_2106_2214

theorem coverage_row2106 :
    checkPairCoverage directData pair2106 = true := by
  apply row_coverage_of_columns directData pair2106 columns041
    (by rw [pair_query2106.xor, columns_query041])
    ⟨7, by decide⟩
  exact pair_query2106.decode

theorem row_a048_c066 : integerRowAt 48 66 = true := by
  exact integerRowAt_of_checked 48 66 (by decide) checked_row2106

theorem coverage_a048_c066 : pairCoverageAt 48 66 = true := by
  exact pairCoverageAt_of_checked 48 66 (by decide) coverage_row2106

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
