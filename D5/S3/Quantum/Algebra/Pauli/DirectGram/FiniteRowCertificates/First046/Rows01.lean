/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a046_c061 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/Rows01.row_a046_c061
   digest: Exact row_a046_c061 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First046.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2062 :
    checkIntSupportedRow integerGrams directData pair2062 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2062.xor, columns_query053, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2062_0314
  · exact coefficient_2062_1185
  · exact coefficient_2062_1485
  · exact coefficient_2062_1596
  · exact coefficient_2062_1730
  · exact coefficient_2062_1768
  · exact coefficient_2062_1798
  · exact coefficient_2062_1952
  · exact coefficient_2062_2062

theorem coverage_row2062 :
    checkPairCoverage directData pair2062 = true := by
  apply row_coverage_of_columns directData pair2062 columns053
    (by rw [pair_query2062.xor, columns_query053])
    ⟨8, by decide⟩
  exact pair_query2062.decode

theorem row_a046_c061 : integerRowAt 46 61 = true := by
  exact integerRowAt_of_checked 46 61 (by decide) checked_row2062

theorem coverage_a046_c061 : pairCoverageAt 46 61 = true := by
  exact pairCoverageAt_of_checked 46 61 (by decide) coverage_row2062

theorem checked_row2063 :
    checkIntSupportedRow integerGrams directData pair2063 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2063.xor, columns_query117, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2063_0556
  · exact coefficient_2063_1231
  · exact coefficient_2063_1524
  · exact coefficient_2063_1597
  · exact coefficient_2063_1736
  · exact coefficient_2063_1762
  · exact coefficient_2063_1797
  · exact coefficient_2063_1977
  · exact coefficient_2063_2063

theorem coverage_row2063 :
    checkPairCoverage directData pair2063 = true := by
  apply row_coverage_of_columns directData pair2063 columns117
    (by rw [pair_query2063.xor, columns_query117])
    ⟨8, by decide⟩
  exact pair_query2063.decode

theorem row_a046_c062 : integerRowAt 46 62 = true := by
  exact integerRowAt_of_checked 46 62 (by decide) checked_row2063

theorem coverage_a046_c062 : pairCoverageAt 46 62 = true := by
  exact pairCoverageAt_of_checked 46 62 (by decide) coverage_row2063

theorem checked_row2064 :
    checkIntSupportedRow integerGrams directData pair2064 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2064.xor, columns_query113, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2064_0782
  · exact coefficient_2064_1276
  · exact coefficient_2064_1562
  · exact coefficient_2064_1598
  · exact coefficient_2064_1735
  · exact coefficient_2064_1766
  · exact coefficient_2064_1793
  · exact coefficient_2064_2001
  · exact coefficient_2064_2064

theorem coverage_row2064 :
    checkPairCoverage directData pair2064 = true := by
  apply row_coverage_of_columns directData pair2064 columns113
    (by rw [pair_query2064.xor, columns_query113])
    ⟨8, by decide⟩
  exact pair_query2064.decode

theorem row_a046_c063 : integerRowAt 46 63 = true := by
  exact integerRowAt_of_checked 46 63 (by decide) checked_row2064

theorem coverage_a046_c063 : pairCoverageAt 46 63 = true := by
  exact pairCoverageAt_of_checked 46 63 (by decide) coverage_row2064

theorem checked_row2065 :
    checkIntSupportedRow integerGrams directData pair2065 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2065.xor, columns_query051, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2065_0055
  · exact coefficient_2065_0992
  · exact coefficient_2065_1312
  · exact coefficient_2065_1356
  · exact coefficient_2065_1399
  · exact coefficient_2065_1441
  · exact coefficient_2065_1482
  · exact coefficient_2065_1522
  · exact coefficient_2065_1561
  · exact coefficient_2065_1599
  · exact coefficient_2065_1841
  · exact coefficient_2065_2024
  · exact coefficient_2065_2037
  · exact coefficient_2065_2065

theorem coverage_row2065 :
    checkPairCoverage directData pair2065 = true := by
  apply row_coverage_of_columns directData pair2065 columns051
    (by rw [pair_query2065.xor, columns_query051])
    ⟨13, by decide⟩
  exact pair_query2065.decode

theorem row_a046_c064 : integerRowAt 46 64 = true := by
  exact integerRowAt_of_checked 46 64 (by decide) checked_row2065

theorem coverage_a046_c064 : pairCoverageAt 46 64 = true := by
  exact pairCoverageAt_of_checked 46 64 (by decide) coverage_row2065

theorem checked_row2066 :
    checkIntSupportedRow integerGrams directData pair2066 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2066.xor, columns_query019, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2066_0054
  · exact coefficient_2066_0983
  · exact coefficient_2066_1034
  · exact coefficient_2066_1084
  · exact coefficient_2066_1133
  · exact coefficient_2066_1181
  · exact coefficient_2066_1228
  · exact coefficient_2066_1274
  · exact coefficient_2066_1321
  · exact coefficient_2066_1600
  · exact coefficient_2066_1840
  · exact coefficient_2066_2015
  · exact coefficient_2066_2046
  · exact coefficient_2066_2066

theorem coverage_row2066 :
    checkPairCoverage directData pair2066 = true := by
  apply row_coverage_of_columns directData pair2066 columns019
    (by rw [pair_query2066.xor, columns_query019])
    ⟨13, by decide⟩
  exact pair_query2066.decode

theorem row_a046_c065 : integerRowAt 46 65 = true := by
  exact integerRowAt_of_checked 46 65 (by decide) checked_row2066

theorem coverage_a046_c065 : pairCoverageAt 46 65 = true := by
  exact pairCoverageAt_of_checked 46 65 (by decide) coverage_row2066

theorem checked_row2067 :
    checkIntSupportedRow integerGrams directData pair2067 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2067.xor, columns_query017, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2067_0047
  · exact coefficient_2067_0114
  · exact coefficient_2067_0180
  · exact coefficient_2067_0245
  · exact coefficient_2067_0309
  · exact coefficient_2067_0552
  · exact coefficient_2067_0779
  · exact coefficient_2067_0990
  · exact coefficient_2067_1320
  · exact coefficient_2067_1601
  · exact coefficient_2067_1833
  · exact coefficient_2067_1863
  · exact coefficient_2067_1892
  · exact coefficient_2067_1920
  · exact coefficient_2067_1947
  · exact coefficient_2067_1973
  · exact coefficient_2067_1998
  · exact coefficient_2067_2022
  · exact coefficient_2067_2045
  · exact coefficient_2067_2067

theorem coverage_row2067 :
    checkPairCoverage directData pair2067 = true := by
  apply row_coverage_of_columns directData pair2067 columns017
    (by rw [pair_query2067.xor, columns_query017])
    ⟨19, by decide⟩
  exact pair_query2067.decode

theorem row_a046_c066 : integerRowAt 46 66 = true := by
  exact integerRowAt_of_checked 46 66 (by decide) checked_row2067

theorem coverage_a046_c066 : pairCoverageAt 46 66 = true := by
  exact pairCoverageAt_of_checked 46 66 (by decide) coverage_row2067

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
