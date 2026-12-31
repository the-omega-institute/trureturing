/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a047_c059 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Rows01.row_a047_c059
   digest: Exact row_a047_c059 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First047.Columns32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2080 :
    checkIntSupportedRow integerGrams directData pair2080 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2080.xor, columns_query137, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2080_0039
  · exact coefficient_2080_0106
  · exact coefficient_2080_0168
  · exact coefficient_2080_0233
  · exact coefficient_2080_0422
  · exact coefficient_2080_0657
  · exact coefficient_2080_0876
  · exact coefficient_2080_1079
  · exact coefficient_2080_1395
  · exact coefficient_2080_1662
  · exact coefficient_2080_2080
  · exact coefficient_2080_2100
  · exact coefficient_2080_2115
  · exact coefficient_2080_2133

theorem coverage_row2080 :
    checkPairCoverage directData pair2080 = true := by
  apply row_coverage_of_columns directData pair2080 columns137
    (by rw [pair_query2080.xor, columns_query137])
    ⟨10, by decide⟩
  exact pair_query2080.decode

theorem row_a047_c059 : integerRowAt 47 59 = true := by
  exact integerRowAt_of_checked 47 59 (by decide) checked_row2080

theorem coverage_a047_c059 : pairCoverageAt 47 59 = true := by
  exact pairCoverageAt_of_checked 47 59 (by decide) coverage_row2080

theorem checked_row2081 :
    checkIntSupportedRow integerGrams directData pair2081 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2081.xor, columns_query129, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2081_0040
  · exact coefficient_2081_0105
  · exact coefficient_2081_0169
  · exact coefficient_2081_0232
  · exact coefficient_2081_0482
  · exact coefficient_2081_0713
  · exact coefficient_2081_0928
  · exact coefficient_2081_1127
  · exact coefficient_2081_1436
  · exact coefficient_2081_1696
  · exact coefficient_2081_2081
  · exact coefficient_2081_2099
  · exact coefficient_2081_2116
  · exact coefficient_2081_2132

theorem coverage_row2081 :
    checkPairCoverage directData pair2081 = true := by
  apply row_coverage_of_columns directData pair2081 columns129
    (by rw [pair_query2081.xor, columns_query129])
    ⟨10, by decide⟩
  exact pair_query2081.decode

theorem row_a047_c060 : integerRowAt 47 60 = true := by
  exact integerRowAt_of_checked 47 60 (by decide) checked_row2081

theorem coverage_a047_c060 : pairCoverageAt 47 60 = true := by
  exact pairCoverageAt_of_checked 47 60 (by decide) coverage_row2081

theorem checked_row2082 :
    checkIntSupportedRow integerGrams directData pair2082 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2082.xor, columns_query005, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2082_0041
  · exact coefficient_2082_0295
  · exact coefficient_2082_0358
  · exact coefficient_2082_0420
  · exact coefficient_2082_0481
  · exact coefficient_2082_0543
  · exact coefficient_2082_0768
  · exact coefficient_2082_1174
  · exact coefficient_2082_1476
  · exact coefficient_2082_1729
  · exact coefficient_2082_2082
  · exact coefficient_2082_2148
  · exact coefficient_2082_2169
  · exact coefficient_2082_2182

theorem coverage_row2082 :
    checkPairCoverage directData pair2082 = true := by
  apply row_coverage_of_columns directData pair2082 columns005
    (by rw [pair_query2082.xor, columns_query005])
    ⟨10, by decide⟩
  exact pair_query2082.decode

theorem row_a047_c061 : integerRowAt 47 61 = true := by
  exact integerRowAt_of_checked 47 61 (by decide) checked_row2082

theorem coverage_a047_c061 : pairCoverageAt 47 61 = true := by
  exact pairCoverageAt_of_checked 47 61 (by decide) coverage_row2082

theorem checked_row2083 :
    checkIntSupportedRow integerGrams directData pair2083 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2083.xor, columns_query069, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2083_0042
  · exact coefficient_2083_0301
  · exact coefficient_2083_0537
  · exact coefficient_2083_0596
  · exact coefficient_2083_0654
  · exact coefficient_2083_0711
  · exact coefficient_2083_0767
  · exact coefficient_2083_1220
  · exact coefficient_2083_1515
  · exact coefficient_2083_1761
  · exact coefficient_2083_2083
  · exact coefficient_2083_2154
  · exact coefficient_2083_2163
  · exact coefficient_2083_2181

theorem coverage_row2083 :
    checkPairCoverage directData pair2083 = true := by
  apply row_coverage_of_columns directData pair2083 columns069
    (by rw [pair_query2083.xor, columns_query069])
    ⟨10, by decide⟩
  exact pair_query2083.decode

theorem row_a047_c062 : integerRowAt 47 62 = true := by
  exact integerRowAt_of_checked 47 62 (by decide) checked_row2083

theorem coverage_a047_c062 : pairCoverageAt 47 62 = true := by
  exact pairCoverageAt_of_checked 47 62 (by decide) coverage_row2083

theorem checked_row2084 :
    checkIntSupportedRow integerGrams directData pair2084 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2084.xor, columns_query065, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2084_0043
  · exact coefficient_2084_0300
  · exact coefficient_2084_0541
  · exact coefficient_2084_0763
  · exact coefficient_2084_0818
  · exact coefficient_2084_0872
  · exact coefficient_2084_0925
  · exact coefficient_2084_1265
  · exact coefficient_2084_1553
  · exact coefficient_2084_1792
  · exact coefficient_2084_2084
  · exact coefficient_2084_2153
  · exact coefficient_2084_2167
  · exact coefficient_2084_2177

theorem coverage_row2084 :
    checkPairCoverage directData pair2084 = true := by
  apply row_coverage_of_columns directData pair2084 columns065
    (by rw [pair_query2084.xor, columns_query065])
    ⟨10, by decide⟩
  exact pair_query2084.decode

theorem row_a047_c063 : integerRowAt 47 63 = true := by
  exact integerRowAt_of_checked 47 63 (by decide) checked_row2084

theorem coverage_a047_c063 : pairCoverageAt 47 63 = true := by
  exact pairCoverageAt_of_checked 47 63 (by decide) coverage_row2084

theorem checked_row2085 :
    checkIntSupportedRow integerGrams directData pair2085 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2085.xor, columns_query003, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2085_0044
  · exact coefficient_2085_0973
  · exact coefficient_2085_1024
  · exact coefficient_2085_1074
  · exact coefficient_2085_1123
  · exact coefficient_2085_1171
  · exact coefficient_2085_1218
  · exact coefficient_2085_1264
  · exact coefficient_2085_1311
  · exact coefficient_2085_1590
  · exact coefficient_2085_2085
  · exact coefficient_2085_2190
  · exact coefficient_2085_2211
  · exact coefficient_2085_2221

theorem coverage_row2085 :
    checkPairCoverage directData pair2085 = true := by
  apply row_coverage_of_columns directData pair2085 columns003
    (by rw [pair_query2085.xor, columns_query003])
    ⟨10, by decide⟩
  exact pair_query2085.decode

theorem row_a047_c064 : integerRowAt 47 64 = true := by
  exact integerRowAt_of_checked 47 64 (by decide) checked_row2085

theorem coverage_a047_c064 : pairCoverageAt 47 64 = true := by
  exact pairCoverageAt_of_checked 47 64 (by decide) coverage_row2085

theorem checked_row2086 :
    checkIntSupportedRow integerGrams directData pair2086 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2086.xor, columns_query035, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2086_0045
  · exact coefficient_2086_0982
  · exact coefficient_2086_1302
  · exact coefficient_2086_1346
  · exact coefficient_2086_1389
  · exact coefficient_2086_1431
  · exact coefficient_2086_1472
  · exact coefficient_2086_1512
  · exact coefficient_2086_1551
  · exact coefficient_2086_1589
  · exact coefficient_2086_2086
  · exact coefficient_2086_2199
  · exact coefficient_2086_2202
  · exact coefficient_2086_2220

theorem coverage_row2086 :
    checkPairCoverage directData pair2086 = true := by
  apply row_coverage_of_columns directData pair2086 columns035
    (by rw [pair_query2086.xor, columns_query035])
    ⟨10, by decide⟩
  exact pair_query2086.decode

theorem row_a047_c065 : integerRowAt 47 65 = true := by
  exact integerRowAt_of_checked 47 65 (by decide) checked_row2086

theorem coverage_a047_c065 : pairCoverageAt 47 65 = true := by
  exact pairCoverageAt_of_checked 47 65 (by decide) coverage_row2086

theorem checked_row2087 :
    checkIntSupportedRow integerGrams directData pair2087 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2087.xor, columns_query033, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2087_0046
  · exact coefficient_2087_0981
  · exact coefficient_2087_1309
  · exact coefficient_2087_1582
  · exact coefficient_2087_1619
  · exact coefficient_2087_1655
  · exact coefficient_2087_1690
  · exact coefficient_2087_1724
  · exact coefficient_2087_1757
  · exact coefficient_2087_1789
  · exact coefficient_2087_2087
  · exact coefficient_2087_2198
  · exact coefficient_2087_2209
  · exact coefficient_2087_2213

theorem coverage_row2087 :
    checkPairCoverage directData pair2087 = true := by
  apply row_coverage_of_columns directData pair2087 columns033
    (by rw [pair_query2087.xor, columns_query033])
    ⟨10, by decide⟩
  exact pair_query2087.decode

theorem row_a047_c066 : integerRowAt 47 66 = true := by
  exact integerRowAt_of_checked 47 66 (by decide) checked_row2087

theorem coverage_a047_c066 : pairCoverageAt 47 66 = true := by
  exact pairCoverageAt_of_checked 47 66 (by decide) coverage_row2087

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
