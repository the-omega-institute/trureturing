/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a045_c059 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/Rows01.row_a045_c059
   digest: Exact row_a045_c059 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2039 :
    checkIntSupportedRow integerGrams directData pair2039 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2039.xor, columns_query187, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2039_0186
  · exact coefficient_2039_1091
  · exact coefficient_2039_1314
  · exact coefficient_2039_1358
  · exact coefficient_2039_1397
  · exact coefficient_2039_1439
  · exact coefficient_2039_1670
  · exact coefficient_2039_1898
  · exact coefficient_2039_2039

theorem coverage_row2039 :
    checkPairCoverage directData pair2039 = true := by
  apply row_coverage_of_columns directData pair2039 columns187
    (by rw [pair_query2039.xor, columns_query187])
    ⟨8, by decide⟩
  exact pair_query2039.decode

theorem row_a045_c059 : integerRowAt 45 59 = true := by
  exact integerRowAt_of_checked 45 59 (by decide) checked_row2039

theorem coverage_a045_c059 : pairCoverageAt 45 59 = true := by
  exact pairCoverageAt_of_checked 45 59 (by decide) coverage_row2039

theorem checked_row2040 :
    checkIntSupportedRow integerGrams directData pair2040 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2040.xor, columns_query179, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2040_0250
  · exact coefficient_2040_1139
  · exact coefficient_2040_1315
  · exact coefficient_2040_1357
  · exact coefficient_2040_1398
  · exact coefficient_2040_1438
  · exact coefficient_2040_1704
  · exact coefficient_2040_1925
  · exact coefficient_2040_2040

theorem coverage_row2040 :
    checkPairCoverage directData pair2040 = true := by
  apply row_coverage_of_columns directData pair2040 columns179
    (by rw [pair_query2040.xor, columns_query179])
    ⟨8, by decide⟩
  exact pair_query2040.decode

theorem row_a045_c060 : integerRowAt 45 60 = true := by
  exact integerRowAt_of_checked 45 60 (by decide) checked_row2040

theorem coverage_a045_c060 : pairCoverageAt 45 60 = true := by
  exact pairCoverageAt_of_checked 45 60 (by decide) coverage_row2040

theorem checked_row2041 :
    checkIntSupportedRow integerGrams directData pair2041 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2041.xor, columns_query055, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2041_0313
  · exact coefficient_2041_1186
  · exact coefficient_2041_1316
  · exact coefficient_2041_1478
  · exact coefficient_2041_1523
  · exact coefficient_2041_1560
  · exact coefficient_2041_1737
  · exact coefficient_2041_1951
  · exact coefficient_2041_2041

theorem coverage_row2041 :
    checkPairCoverage directData pair2041 = true := by
  apply row_coverage_of_columns directData pair2041 columns055
    (by rw [pair_query2041.xor, columns_query055])
    ⟨8, by decide⟩
  exact pair_query2041.decode

theorem row_a045_c061 : integerRowAt 45 61 = true := by
  exact integerRowAt_of_checked 45 61 (by decide) checked_row2041

theorem coverage_a045_c061 : pairCoverageAt 45 61 = true := by
  exact pairCoverageAt_of_checked 45 61 (by decide) coverage_row2041

theorem checked_row2042 :
    checkIntSupportedRow integerGrams directData pair2042 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2042.xor, columns_query119, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2042_0555
  · exact coefficient_2042_1232
  · exact coefficient_2042_1317
  · exact coefficient_2042_1484
  · exact coefficient_2042_1517
  · exact coefficient_2042_1559
  · exact coefficient_2042_1769
  · exact coefficient_2042_1976
  · exact coefficient_2042_2042

theorem coverage_row2042 :
    checkPairCoverage directData pair2042 = true := by
  apply row_coverage_of_columns directData pair2042 columns119
    (by rw [pair_query2042.xor, columns_query119])
    ⟨8, by decide⟩
  exact pair_query2042.decode

theorem row_a045_c062 : integerRowAt 45 62 = true := by
  exact integerRowAt_of_checked 45 62 (by decide) checked_row2042

theorem coverage_a045_c062 : pairCoverageAt 45 62 = true := by
  exact pairCoverageAt_of_checked 45 62 (by decide) coverage_row2042

theorem checked_row2043 :
    checkIntSupportedRow integerGrams directData pair2043 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2043.xor, columns_query115, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2043_0781
  · exact coefficient_2043_1277
  · exact coefficient_2043_1318
  · exact coefficient_2043_1483
  · exact coefficient_2043_1521
  · exact coefficient_2043_1555
  · exact coefficient_2043_1800
  · exact coefficient_2043_2000
  · exact coefficient_2043_2043

theorem coverage_row2043 :
    checkPairCoverage directData pair2043 = true := by
  apply row_coverage_of_columns directData pair2043 columns115
    (by rw [pair_query2043.xor, columns_query115])
    ⟨8, by decide⟩
  exact pair_query2043.decode

theorem row_a045_c063 : integerRowAt 45 63 = true := by
  exact integerRowAt_of_checked 45 63 (by decide) checked_row2043

theorem coverage_a045_c063 : pairCoverageAt 45 63 = true := by
  exact pairCoverageAt_of_checked 45 63 (by decide) coverage_row2043

theorem checked_row2044 :
    checkIntSupportedRow integerGrams directData pair2044 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2044.xor, columns_query049, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2044_0056
  · exact coefficient_2044_0991
  · exact coefficient_2044_1319
  · exact coefficient_2044_1592
  · exact coefficient_2044_1629
  · exact coefficient_2044_1665
  · exact coefficient_2044_1700
  · exact coefficient_2044_1734
  · exact coefficient_2044_1767
  · exact coefficient_2044_1799
  · exact coefficient_2044_1842
  · exact coefficient_2044_2023
  · exact coefficient_2044_2044
  · exact coefficient_2044_2058

theorem coverage_row2044 :
    checkPairCoverage directData pair2044 = true := by
  apply row_coverage_of_columns directData pair2044 columns049
    (by rw [pair_query2044.xor, columns_query049])
    ⟨12, by decide⟩
  exact pair_query2044.decode

theorem row_a045_c064 : integerRowAt 45 64 = true := by
  exact integerRowAt_of_checked 45 64 (by decide) checked_row2044

theorem coverage_a045_c064 : pairCoverageAt 45 64 = true := by
  exact pairCoverageAt_of_checked 45 64 (by decide) coverage_row2044

theorem checked_row2045 :
    checkIntSupportedRow integerGrams directData pair2045 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2045.xor, columns_query017, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2045_0047
  · exact coefficient_2045_0114
  · exact coefficient_2045_0180
  · exact coefficient_2045_0245
  · exact coefficient_2045_0309
  · exact coefficient_2045_0552
  · exact coefficient_2045_0779
  · exact coefficient_2045_0990
  · exact coefficient_2045_1320
  · exact coefficient_2045_1601
  · exact coefficient_2045_1833
  · exact coefficient_2045_1863
  · exact coefficient_2045_1892
  · exact coefficient_2045_1920
  · exact coefficient_2045_1947
  · exact coefficient_2045_1973
  · exact coefficient_2045_1998
  · exact coefficient_2045_2022
  · exact coefficient_2045_2045
  · exact coefficient_2045_2067

theorem coverage_row2045 :
    checkPairCoverage directData pair2045 = true := by
  apply row_coverage_of_columns directData pair2045 columns017
    (by rw [pair_query2045.xor, columns_query017])
    ⟨18, by decide⟩
  exact pair_query2045.decode

theorem row_a045_c065 : integerRowAt 45 65 = true := by
  exact integerRowAt_of_checked 45 65 (by decide) checked_row2045

theorem coverage_a045_c065 : pairCoverageAt 45 65 = true := by
  exact pairCoverageAt_of_checked 45 65 (by decide) coverage_row2045

theorem checked_row2046 :
    checkIntSupportedRow integerGrams directData pair2046 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2046.xor, columns_query019, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2046_0054
  · exact coefficient_2046_0983
  · exact coefficient_2046_1034
  · exact coefficient_2046_1084
  · exact coefficient_2046_1133
  · exact coefficient_2046_1181
  · exact coefficient_2046_1228
  · exact coefficient_2046_1274
  · exact coefficient_2046_1321
  · exact coefficient_2046_1600
  · exact coefficient_2046_1840
  · exact coefficient_2046_2015
  · exact coefficient_2046_2046
  · exact coefficient_2046_2066

theorem coverage_row2046 :
    checkPairCoverage directData pair2046 = true := by
  apply row_coverage_of_columns directData pair2046 columns019
    (by rw [pair_query2046.xor, columns_query019])
    ⟨12, by decide⟩
  exact pair_query2046.decode

theorem row_a045_c066 : integerRowAt 45 66 = true := by
  exact integerRowAt_of_checked 45 66 (by decide) checked_row2046

theorem coverage_a045_c066 : pairCoverageAt 45 66 = true := by
  exact pairCoverageAt_of_checked 45 66 (by decide) coverage_row2046

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
