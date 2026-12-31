/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst055 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055.rowsFirst055
   digest: Exact rowsFirst055 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First055.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2200 :
    checkIntSupportedRow integerGrams directData pair2200 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2200.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2200_0000
  · exact coefficient_2200_0067
  · exact coefficient_2200_0133
  · exact coefficient_2200_0198
  · exact coefficient_2200_0262
  · exact coefficient_2200_0325
  · exact coefficient_2200_0387
  · exact coefficient_2200_0448
  · exact coefficient_2200_0508
  · exact coefficient_2200_0567
  · exact coefficient_2200_0625
  · exact coefficient_2200_0682
  · exact coefficient_2200_0738
  · exact coefficient_2200_0793
  · exact coefficient_2200_0847
  · exact coefficient_2200_0900
  · exact coefficient_2200_0952
  · exact coefficient_2200_1003
  · exact coefficient_2200_1053
  · exact coefficient_2200_1102
  · exact coefficient_2200_1150
  · exact coefficient_2200_1197
  · exact coefficient_2200_1243
  · exact coefficient_2200_1288
  · exact coefficient_2200_1332
  · exact coefficient_2200_1375
  · exact coefficient_2200_1417
  · exact coefficient_2200_1458
  · exact coefficient_2200_1498
  · exact coefficient_2200_1537
  · exact coefficient_2200_1575
  · exact coefficient_2200_1612
  · exact coefficient_2200_1648
  · exact coefficient_2200_1683
  · exact coefficient_2200_1717
  · exact coefficient_2200_1750
  · exact coefficient_2200_1782
  · exact coefficient_2200_1813
  · exact coefficient_2200_1843
  · exact coefficient_2200_1872
  · exact coefficient_2200_1900
  · exact coefficient_2200_1927
  · exact coefficient_2200_1953
  · exact coefficient_2200_1978
  · exact coefficient_2200_2002
  · exact coefficient_2200_2025
  · exact coefficient_2200_2047
  · exact coefficient_2200_2068
  · exact coefficient_2200_2088
  · exact coefficient_2200_2107
  · exact coefficient_2200_2125
  · exact coefficient_2200_2142
  · exact coefficient_2200_2158
  · exact coefficient_2200_2173
  · exact coefficient_2200_2187
  · exact coefficient_2200_2200
  · exact coefficient_2200_2212
  · exact coefficient_2200_2223
  · exact coefficient_2200_2233
  · exact coefficient_2200_2242
  · exact coefficient_2200_2250
  · exact coefficient_2200_2257
  · exact coefficient_2200_2263
  · exact coefficient_2200_2268
  · exact coefficient_2200_2272
  · exact coefficient_2200_2275
  · exact coefficient_2200_2277

theorem coverage_row2200 :
    checkPairCoverage directData pair2200 = true := by
  apply row_coverage_of_columns directData pair2200 columns000
    (by rw [pair_query2200.xor, columns_query000])
    ⟨55, by decide⟩
  exact pair_query2200.decode

theorem row_a055_c055 : integerRowAt 55 55 = true := by
  exact integerRowAt_of_checked 55 55 (by decide) checked_row2200

theorem coverage_a055_c055 : pairCoverageAt 55 55 = true := by
  exact pairCoverageAt_of_checked 55 55 (by decide) coverage_row2200

theorem checked_row2201 :
    checkIntSupportedRow integerGrams directData pair2201 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2201.xor, columns_query002, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2201_0016
  · exact coefficient_2201_0083
  · exact coefficient_2201_0149
  · exact coefficient_2201_0214
  · exact coefficient_2201_0278
  · exact coefficient_2201_0521
  · exact coefficient_2201_0748
  · exact coefficient_2201_1295
  · exact coefficient_2201_1339
  · exact coefficient_2201_1382
  · exact coefficient_2201_1424
  · exact coefficient_2201_1465
  · exact coefficient_2201_1505
  · exact coefficient_2201_1544
  · exact coefficient_2201_1820
  · exact coefficient_2201_2026
  · exact coefficient_2201_2075
  · exact coefficient_2201_2201
  · exact coefficient_2201_2230
  · exact coefficient_2201_2276

theorem coverage_row2201 :
    checkPairCoverage directData pair2201 = true := by
  apply row_coverage_of_columns directData pair2201 columns002
    (by rw [pair_query2201.xor, columns_query002])
    ⟨17, by decide⟩
  exact pair_query2201.decode

theorem row_a055_c056 : integerRowAt 55 56 = true := by
  exact integerRowAt_of_checked 55 56 (by decide) checked_row2201

theorem coverage_a055_c056 : pairCoverageAt 55 56 = true := by
  exact pairCoverageAt_of_checked 55 56 (by decide) coverage_row2201

theorem checked_row2202 :
    checkIntSupportedRow integerGrams directData pair2202 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2202.xor, columns_query035, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2202_0045
  · exact coefficient_2202_0982
  · exact coefficient_2202_1302
  · exact coefficient_2202_1346
  · exact coefficient_2202_1389
  · exact coefficient_2202_1431
  · exact coefficient_2202_1472
  · exact coefficient_2202_1512
  · exact coefficient_2202_1551
  · exact coefficient_2202_1589
  · exact coefficient_2202_2086
  · exact coefficient_2202_2199
  · exact coefficient_2202_2202
  · exact coefficient_2202_2220

theorem coverage_row2202 :
    checkPairCoverage directData pair2202 = true := by
  apply row_coverage_of_columns directData pair2202 columns035
    (by rw [pair_query2202.xor, columns_query035])
    ⟨12, by decide⟩
  exact pair_query2202.decode

theorem row_a055_c057 : integerRowAt 55 57 = true := by
  exact integerRowAt_of_checked 55 57 (by decide) checked_row2202

theorem coverage_a055_c057 : pairCoverageAt 55 57 = true := by
  exact pairCoverageAt_of_checked 55 57 (by decide) coverage_row2202

theorem checked_row2203 :
    checkIntSupportedRow integerGrams directData pair2203 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2203.xor, columns_query043, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2203_0111
  · exact coefficient_2203_1032
  · exact coefficient_2203_1303
  · exact coefficient_2203_1345
  · exact coefficient_2203_1390
  · exact coefficient_2203_1430
  · exact coefficient_2203_1625
  · exact coefficient_2203_2105
  · exact coefficient_2203_2203

theorem coverage_row2203 :
    checkPairCoverage directData pair2203 = true := by
  apply row_coverage_of_columns directData pair2203 columns043
    (by rw [pair_query2203.xor, columns_query043])
    ⟨8, by decide⟩
  exact pair_query2203.decode

theorem row_a055_c058 : integerRowAt 55 58 = true := by
  exact integerRowAt_of_checked 55 58 (by decide) checked_row2203

theorem coverage_a055_c058 : pairCoverageAt 55 58 = true := by
  exact pairCoverageAt_of_checked 55 58 (by decide) coverage_row2203

theorem checked_row2204 :
    checkIntSupportedRow integerGrams directData pair2204 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2204.xor, columns_query171, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2204_0176
  · exact coefficient_2204_1081
  · exact coefficient_2204_1304
  · exact coefficient_2204_1348
  · exact coefficient_2204_1387
  · exact coefficient_2204_1429
  · exact coefficient_2204_1660
  · exact coefficient_2204_2123
  · exact coefficient_2204_2204

theorem coverage_row2204 :
    checkPairCoverage directData pair2204 = true := by
  apply row_coverage_of_columns directData pair2204 columns171
    (by rw [pair_query2204.xor, columns_query171])
    ⟨8, by decide⟩
  exact pair_query2204.decode

theorem row_a055_c059 : integerRowAt 55 59 = true := by
  exact integerRowAt_of_checked 55 59 (by decide) checked_row2204

theorem coverage_a055_c059 : pairCoverageAt 55 59 = true := by
  exact pairCoverageAt_of_checked 55 59 (by decide) coverage_row2204

theorem checked_row2205 :
    checkIntSupportedRow integerGrams directData pair2205 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2205.xor, columns_query163, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2205_0240
  · exact coefficient_2205_1129
  · exact coefficient_2205_1305
  · exact coefficient_2205_1347
  · exact coefficient_2205_1388
  · exact coefficient_2205_1428
  · exact coefficient_2205_1694
  · exact coefficient_2205_2140
  · exact coefficient_2205_2205

theorem coverage_row2205 :
    checkPairCoverage directData pair2205 = true := by
  apply row_coverage_of_columns directData pair2205 columns163
    (by rw [pair_query2205.xor, columns_query163])
    ⟨8, by decide⟩
  exact pair_query2205.decode

theorem row_a055_c060 : integerRowAt 55 60 = true := by
  exact integerRowAt_of_checked 55 60 (by decide) checked_row2205

theorem coverage_a055_c060 : pairCoverageAt 55 60 = true := by
  exact pairCoverageAt_of_checked 55 60 (by decide) coverage_row2205

theorem checked_row2206 :
    checkIntSupportedRow integerGrams directData pair2206 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2206.xor, columns_query039, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2206_0303
  · exact coefficient_2206_1176
  · exact coefficient_2206_1306
  · exact coefficient_2206_1468
  · exact coefficient_2206_1513
  · exact coefficient_2206_1550
  · exact coefficient_2206_1727
  · exact coefficient_2206_2156
  · exact coefficient_2206_2206

theorem coverage_row2206 :
    checkPairCoverage directData pair2206 = true := by
  apply row_coverage_of_columns directData pair2206 columns039
    (by rw [pair_query2206.xor, columns_query039])
    ⟨8, by decide⟩
  exact pair_query2206.decode

theorem row_a055_c061 : integerRowAt 55 61 = true := by
  exact integerRowAt_of_checked 55 61 (by decide) checked_row2206

theorem coverage_a055_c061 : pairCoverageAt 55 61 = true := by
  exact pairCoverageAt_of_checked 55 61 (by decide) coverage_row2206

theorem checked_row2207 :
    checkIntSupportedRow integerGrams directData pair2207 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2207.xor, columns_query103, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2207_0545
  · exact coefficient_2207_1222
  · exact coefficient_2207_1307
  · exact coefficient_2207_1474
  · exact coefficient_2207_1507
  · exact coefficient_2207_1549
  · exact coefficient_2207_1759
  · exact coefficient_2207_2171
  · exact coefficient_2207_2207

theorem coverage_row2207 :
    checkPairCoverage directData pair2207 = true := by
  apply row_coverage_of_columns directData pair2207 columns103
    (by rw [pair_query2207.xor, columns_query103])
    ⟨8, by decide⟩
  exact pair_query2207.decode

theorem row_a055_c062 : integerRowAt 55 62 = true := by
  exact integerRowAt_of_checked 55 62 (by decide) checked_row2207

theorem coverage_a055_c062 : pairCoverageAt 55 62 = true := by
  exact pairCoverageAt_of_checked 55 62 (by decide) coverage_row2207

theorem checked_row2208 :
    checkIntSupportedRow integerGrams directData pair2208 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2208.xor, columns_query099, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2208_0771
  · exact coefficient_2208_1267
  · exact coefficient_2208_1308
  · exact coefficient_2208_1473
  · exact coefficient_2208_1511
  · exact coefficient_2208_1545
  · exact coefficient_2208_1790
  · exact coefficient_2208_2185
  · exact coefficient_2208_2208

theorem coverage_row2208 :
    checkPairCoverage directData pair2208 = true := by
  apply row_coverage_of_columns directData pair2208 columns099
    (by rw [pair_query2208.xor, columns_query099])
    ⟨8, by decide⟩
  exact pair_query2208.decode

theorem row_a055_c063 : integerRowAt 55 63 = true := by
  exact integerRowAt_of_checked 55 63 (by decide) checked_row2208

theorem coverage_a055_c063 : pairCoverageAt 55 63 = true := by
  exact pairCoverageAt_of_checked 55 63 (by decide) coverage_row2208

theorem checked_row2209 :
    checkIntSupportedRow integerGrams directData pair2209 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2209.xor, columns_query033, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2209_0046
  · exact coefficient_2209_0981
  · exact coefficient_2209_1309
  · exact coefficient_2209_1582
  · exact coefficient_2209_1619
  · exact coefficient_2209_1655
  · exact coefficient_2209_1690
  · exact coefficient_2209_1724
  · exact coefficient_2209_1757
  · exact coefficient_2209_1789
  · exact coefficient_2209_2087
  · exact coefficient_2209_2198
  · exact coefficient_2209_2209
  · exact coefficient_2209_2213

theorem coverage_row2209 :
    checkPairCoverage directData pair2209 = true := by
  apply row_coverage_of_columns directData pair2209 columns033
    (by rw [pair_query2209.xor, columns_query033])
    ⟨12, by decide⟩
  exact pair_query2209.decode

theorem row_a055_c064 : integerRowAt 55 64 = true := by
  exact integerRowAt_of_checked 55 64 (by decide) checked_row2209

theorem coverage_a055_c064 : pairCoverageAt 55 64 = true := by
  exact pairCoverageAt_of_checked 55 64 (by decide) coverage_row2209

theorem checked_row2210 :
    checkIntSupportedRow integerGrams directData pair2210 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2210.xor, columns_query001, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2210_0037
  · exact coefficient_2210_0104
  · exact coefficient_2210_0170
  · exact coefficient_2210_0235
  · exact coefficient_2210_0299
  · exact coefficient_2210_0542
  · exact coefficient_2210_0769
  · exact coefficient_2210_0980
  · exact coefficient_2210_1310
  · exact coefficient_2210_1591
  · exact coefficient_2210_2078
  · exact coefficient_2210_2098
  · exact coefficient_2210_2117
  · exact coefficient_2210_2135
  · exact coefficient_2210_2152
  · exact coefficient_2210_2168
  · exact coefficient_2210_2183
  · exact coefficient_2210_2197
  · exact coefficient_2210_2210
  · exact coefficient_2210_2222

theorem coverage_row2210 :
    checkPairCoverage directData pair2210 = true := by
  apply row_coverage_of_columns directData pair2210 columns001
    (by rw [pair_query2210.xor, columns_query001])
    ⟨18, by decide⟩
  exact pair_query2210.decode

theorem row_a055_c065 : integerRowAt 55 65 = true := by
  exact integerRowAt_of_checked 55 65 (by decide) checked_row2210

theorem coverage_a055_c065 : pairCoverageAt 55 65 = true := by
  exact pairCoverageAt_of_checked 55 65 (by decide) coverage_row2210

theorem checked_row2211 :
    checkIntSupportedRow integerGrams directData pair2211 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2211.xor, columns_query003, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2211_0044
  · exact coefficient_2211_0973
  · exact coefficient_2211_1024
  · exact coefficient_2211_1074
  · exact coefficient_2211_1123
  · exact coefficient_2211_1171
  · exact coefficient_2211_1218
  · exact coefficient_2211_1264
  · exact coefficient_2211_1311
  · exact coefficient_2211_1590
  · exact coefficient_2211_2085
  · exact coefficient_2211_2190
  · exact coefficient_2211_2211
  · exact coefficient_2211_2221

theorem coverage_row2211 :
    checkPairCoverage directData pair2211 = true := by
  apply row_coverage_of_columns directData pair2211 columns003
    (by rw [pair_query2211.xor, columns_query003])
    ⟨12, by decide⟩
  exact pair_query2211.decode

theorem row_a055_c066 : integerRowAt 55 66 = true := by
  exact integerRowAt_of_checked 55 66 (by decide) checked_row2211

theorem coverage_a055_c066 : pairCoverageAt 55 66 = true := by
  exact pairCoverageAt_of_checked 55 66 (by decide) coverage_row2211

theorem rowsAt055 (c : CoeffIndex) : integerRowAt 55 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact row_a055_c055
  · exact row_a055_c056
  · exact row_a055_c057
  · exact row_a055_c058
  · exact row_a055_c059
  · exact row_a055_c060
  · exact row_a055_c061
  · exact row_a055_c062
  · exact row_a055_c063
  · exact row_a055_c064
  · exact row_a055_c065
  · exact row_a055_c066

theorem rowsFirst055 : allFin 67 (integerRowAt 55) = true :=
  allFin_complete 67 _ rowsAt055

theorem coverageAt055 (c : CoeffIndex) : pairCoverageAt 55 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact coverage_a055_c055
  · exact coverage_a055_c056
  · exact coverage_a055_c057
  · exact coverage_a055_c058
  · exact coverage_a055_c059
  · exact coverage_a055_c060
  · exact coverage_a055_c061
  · exact coverage_a055_c062
  · exact coverage_a055_c063
  · exact coverage_a055_c064
  · exact coverage_a055_c065
  · exact coverage_a055_c066

theorem coverageFirst055 : allFin 67 (pairCoverageAt 55) = true :=
  allFin_complete 67 _ coverageAt055

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
