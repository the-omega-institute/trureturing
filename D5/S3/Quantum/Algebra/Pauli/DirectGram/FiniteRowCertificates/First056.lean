/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First056
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst056 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First056.rowsFirst056
   digest: Exact rowsFirst056 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First056.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2212 :
    checkIntSupportedRow integerGrams directData pair2212 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2212.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2212_0000
  · exact coefficient_2212_0067
  · exact coefficient_2212_0133
  · exact coefficient_2212_0198
  · exact coefficient_2212_0262
  · exact coefficient_2212_0325
  · exact coefficient_2212_0387
  · exact coefficient_2212_0448
  · exact coefficient_2212_0508
  · exact coefficient_2212_0567
  · exact coefficient_2212_0625
  · exact coefficient_2212_0682
  · exact coefficient_2212_0738
  · exact coefficient_2212_0793
  · exact coefficient_2212_0847
  · exact coefficient_2212_0900
  · exact coefficient_2212_0952
  · exact coefficient_2212_1003
  · exact coefficient_2212_1053
  · exact coefficient_2212_1102
  · exact coefficient_2212_1150
  · exact coefficient_2212_1197
  · exact coefficient_2212_1243
  · exact coefficient_2212_1288
  · exact coefficient_2212_1332
  · exact coefficient_2212_1375
  · exact coefficient_2212_1417
  · exact coefficient_2212_1458
  · exact coefficient_2212_1498
  · exact coefficient_2212_1537
  · exact coefficient_2212_1575
  · exact coefficient_2212_1612
  · exact coefficient_2212_1648
  · exact coefficient_2212_1683
  · exact coefficient_2212_1717
  · exact coefficient_2212_1750
  · exact coefficient_2212_1782
  · exact coefficient_2212_1813
  · exact coefficient_2212_1843
  · exact coefficient_2212_1872
  · exact coefficient_2212_1900
  · exact coefficient_2212_1927
  · exact coefficient_2212_1953
  · exact coefficient_2212_1978
  · exact coefficient_2212_2002
  · exact coefficient_2212_2025
  · exact coefficient_2212_2047
  · exact coefficient_2212_2068
  · exact coefficient_2212_2088
  · exact coefficient_2212_2107
  · exact coefficient_2212_2125
  · exact coefficient_2212_2142
  · exact coefficient_2212_2158
  · exact coefficient_2212_2173
  · exact coefficient_2212_2187
  · exact coefficient_2212_2200
  · exact coefficient_2212_2212
  · exact coefficient_2212_2223
  · exact coefficient_2212_2233
  · exact coefficient_2212_2242
  · exact coefficient_2212_2250
  · exact coefficient_2212_2257
  · exact coefficient_2212_2263
  · exact coefficient_2212_2268
  · exact coefficient_2212_2272
  · exact coefficient_2212_2275
  · exact coefficient_2212_2277

theorem coverage_row2212 :
    checkPairCoverage directData pair2212 = true := by
  apply row_coverage_of_columns directData pair2212 columns000
    (by rw [pair_query2212.xor, columns_query000])
    ⟨56, by decide⟩
  exact pair_query2212.decode

theorem row_a056_c056 : integerRowAt 56 56 = true := by
  exact integerRowAt_of_checked 56 56 (by decide) checked_row2212

theorem coverage_a056_c056 : pairCoverageAt 56 56 = true := by
  exact pairCoverageAt_of_checked 56 56 (by decide) coverage_row2212

theorem checked_row2213 :
    checkIntSupportedRow integerGrams directData pair2213 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2213.xor, columns_query033, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2213_0046
  · exact coefficient_2213_0981
  · exact coefficient_2213_1309
  · exact coefficient_2213_1582
  · exact coefficient_2213_1619
  · exact coefficient_2213_1655
  · exact coefficient_2213_1690
  · exact coefficient_2213_1724
  · exact coefficient_2213_1757
  · exact coefficient_2213_1789
  · exact coefficient_2213_2087
  · exact coefficient_2213_2198
  · exact coefficient_2213_2209
  · exact coefficient_2213_2213

theorem coverage_row2213 :
    checkPairCoverage directData pair2213 = true := by
  apply row_coverage_of_columns directData pair2213 columns033
    (by rw [pair_query2213.xor, columns_query033])
    ⟨13, by decide⟩
  exact pair_query2213.decode

theorem row_a056_c057 : integerRowAt 56 57 = true := by
  exact integerRowAt_of_checked 56 57 (by decide) checked_row2213

theorem coverage_a056_c057 : pairCoverageAt 56 57 = true := by
  exact pairCoverageAt_of_checked 56 57 (by decide) coverage_row2213

theorem checked_row2214 :
    checkIntSupportedRow integerGrams directData pair2214 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2214.xor, columns_query041, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2214_0112
  · exact coefficient_2214_1031
  · exact coefficient_2214_1352
  · exact coefficient_2214_1583
  · exact coefficient_2214_1618
  · exact coefficient_2214_1656
  · exact coefficient_2214_1689
  · exact coefficient_2214_2106
  · exact coefficient_2214_2214

theorem coverage_row2214 :
    checkPairCoverage directData pair2214 = true := by
  apply row_coverage_of_columns directData pair2214 columns041
    (by rw [pair_query2214.xor, columns_query041])
    ⟨8, by decide⟩
  exact pair_query2214.decode

theorem row_a056_c058 : integerRowAt 56 58 = true := by
  exact integerRowAt_of_checked 56 58 (by decide) checked_row2214

theorem coverage_a056_c058 : pairCoverageAt 56 58 = true := by
  exact pairCoverageAt_of_checked 56 58 (by decide) coverage_row2214

theorem checked_row2215 :
    checkIntSupportedRow integerGrams directData pair2215 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2215.xor, columns_query169, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2215_0177
  · exact coefficient_2215_1080
  · exact coefficient_2215_1394
  · exact coefficient_2215_1584
  · exact coefficient_2215_1621
  · exact coefficient_2215_1653
  · exact coefficient_2215_1688
  · exact coefficient_2215_2124
  · exact coefficient_2215_2215

theorem coverage_row2215 :
    checkPairCoverage directData pair2215 = true := by
  apply row_coverage_of_columns directData pair2215 columns169
    (by rw [pair_query2215.xor, columns_query169])
    ⟨8, by decide⟩
  exact pair_query2215.decode

theorem row_a056_c059 : integerRowAt 56 59 = true := by
  exact integerRowAt_of_checked 56 59 (by decide) checked_row2215

theorem coverage_a056_c059 : pairCoverageAt 56 59 = true := by
  exact pairCoverageAt_of_checked 56 59 (by decide) coverage_row2215

theorem checked_row2216 :
    checkIntSupportedRow integerGrams directData pair2216 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2216.xor, columns_query161, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2216_0241
  · exact coefficient_2216_1128
  · exact coefficient_2216_1435
  · exact coefficient_2216_1585
  · exact coefficient_2216_1620
  · exact coefficient_2216_1654
  · exact coefficient_2216_1687
  · exact coefficient_2216_2141
  · exact coefficient_2216_2216

theorem coverage_row2216 :
    checkPairCoverage directData pair2216 = true := by
  apply row_coverage_of_columns directData pair2216 columns161
    (by rw [pair_query2216.xor, columns_query161])
    ⟨8, by decide⟩
  exact pair_query2216.decode

theorem row_a056_c060 : integerRowAt 56 60 = true := by
  exact integerRowAt_of_checked 56 60 (by decide) checked_row2216

theorem coverage_a056_c060 : pairCoverageAt 56 60 = true := by
  exact pairCoverageAt_of_checked 56 60 (by decide) coverage_row2216

theorem checked_row2217 :
    checkIntSupportedRow integerGrams directData pair2217 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2217.xor, columns_query037, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2217_0304
  · exact coefficient_2217_1175
  · exact coefficient_2217_1475
  · exact coefficient_2217_1586
  · exact coefficient_2217_1720
  · exact coefficient_2217_1758
  · exact coefficient_2217_1788
  · exact coefficient_2217_2157
  · exact coefficient_2217_2217

theorem coverage_row2217 :
    checkPairCoverage directData pair2217 = true := by
  apply row_coverage_of_columns directData pair2217 columns037
    (by rw [pair_query2217.xor, columns_query037])
    ⟨8, by decide⟩
  exact pair_query2217.decode

theorem row_a056_c061 : integerRowAt 56 61 = true := by
  exact integerRowAt_of_checked 56 61 (by decide) checked_row2217

theorem coverage_a056_c061 : pairCoverageAt 56 61 = true := by
  exact pairCoverageAt_of_checked 56 61 (by decide) coverage_row2217

theorem checked_row2218 :
    checkIntSupportedRow integerGrams directData pair2218 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2218.xor, columns_query101, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2218_0546
  · exact coefficient_2218_1221
  · exact coefficient_2218_1514
  · exact coefficient_2218_1587
  · exact coefficient_2218_1726
  · exact coefficient_2218_1752
  · exact coefficient_2218_1787
  · exact coefficient_2218_2172
  · exact coefficient_2218_2218

theorem coverage_row2218 :
    checkPairCoverage directData pair2218 = true := by
  apply row_coverage_of_columns directData pair2218 columns101
    (by rw [pair_query2218.xor, columns_query101])
    ⟨8, by decide⟩
  exact pair_query2218.decode

theorem row_a056_c062 : integerRowAt 56 62 = true := by
  exact integerRowAt_of_checked 56 62 (by decide) checked_row2218

theorem coverage_a056_c062 : pairCoverageAt 56 62 = true := by
  exact pairCoverageAt_of_checked 56 62 (by decide) coverage_row2218

theorem checked_row2219 :
    checkIntSupportedRow integerGrams directData pair2219 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2219.xor, columns_query097, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2219_0772
  · exact coefficient_2219_1266
  · exact coefficient_2219_1552
  · exact coefficient_2219_1588
  · exact coefficient_2219_1725
  · exact coefficient_2219_1756
  · exact coefficient_2219_1783
  · exact coefficient_2219_2186
  · exact coefficient_2219_2219

theorem coverage_row2219 :
    checkPairCoverage directData pair2219 = true := by
  apply row_coverage_of_columns directData pair2219 columns097
    (by rw [pair_query2219.xor, columns_query097])
    ⟨8, by decide⟩
  exact pair_query2219.decode

theorem row_a056_c063 : integerRowAt 56 63 = true := by
  exact integerRowAt_of_checked 56 63 (by decide) checked_row2219

theorem coverage_a056_c063 : pairCoverageAt 56 63 = true := by
  exact pairCoverageAt_of_checked 56 63 (by decide) coverage_row2219

theorem checked_row2220 :
    checkIntSupportedRow integerGrams directData pair2220 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2220.xor, columns_query035, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2220_0045
  · exact coefficient_2220_0982
  · exact coefficient_2220_1302
  · exact coefficient_2220_1346
  · exact coefficient_2220_1389
  · exact coefficient_2220_1431
  · exact coefficient_2220_1472
  · exact coefficient_2220_1512
  · exact coefficient_2220_1551
  · exact coefficient_2220_1589
  · exact coefficient_2220_2086
  · exact coefficient_2220_2199
  · exact coefficient_2220_2202
  · exact coefficient_2220_2220

theorem coverage_row2220 :
    checkPairCoverage directData pair2220 = true := by
  apply row_coverage_of_columns directData pair2220 columns035
    (by rw [pair_query2220.xor, columns_query035])
    ⟨13, by decide⟩
  exact pair_query2220.decode

theorem row_a056_c064 : integerRowAt 56 64 = true := by
  exact integerRowAt_of_checked 56 64 (by decide) checked_row2220

theorem coverage_a056_c064 : pairCoverageAt 56 64 = true := by
  exact pairCoverageAt_of_checked 56 64 (by decide) coverage_row2220

theorem checked_row2221 :
    checkIntSupportedRow integerGrams directData pair2221 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2221.xor, columns_query003, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2221_0044
  · exact coefficient_2221_0973
  · exact coefficient_2221_1024
  · exact coefficient_2221_1074
  · exact coefficient_2221_1123
  · exact coefficient_2221_1171
  · exact coefficient_2221_1218
  · exact coefficient_2221_1264
  · exact coefficient_2221_1311
  · exact coefficient_2221_1590
  · exact coefficient_2221_2085
  · exact coefficient_2221_2190
  · exact coefficient_2221_2211
  · exact coefficient_2221_2221

theorem coverage_row2221 :
    checkPairCoverage directData pair2221 = true := by
  apply row_coverage_of_columns directData pair2221 columns003
    (by rw [pair_query2221.xor, columns_query003])
    ⟨13, by decide⟩
  exact pair_query2221.decode

theorem row_a056_c065 : integerRowAt 56 65 = true := by
  exact integerRowAt_of_checked 56 65 (by decide) checked_row2221

theorem coverage_a056_c065 : pairCoverageAt 56 65 = true := by
  exact pairCoverageAt_of_checked 56 65 (by decide) coverage_row2221

theorem checked_row2222 :
    checkIntSupportedRow integerGrams directData pair2222 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2222.xor, columns_query001, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2222_0037
  · exact coefficient_2222_0104
  · exact coefficient_2222_0170
  · exact coefficient_2222_0235
  · exact coefficient_2222_0299
  · exact coefficient_2222_0542
  · exact coefficient_2222_0769
  · exact coefficient_2222_0980
  · exact coefficient_2222_1310
  · exact coefficient_2222_1591
  · exact coefficient_2222_2078
  · exact coefficient_2222_2098
  · exact coefficient_2222_2117
  · exact coefficient_2222_2135
  · exact coefficient_2222_2152
  · exact coefficient_2222_2168
  · exact coefficient_2222_2183
  · exact coefficient_2222_2197
  · exact coefficient_2222_2210
  · exact coefficient_2222_2222

theorem coverage_row2222 :
    checkPairCoverage directData pair2222 = true := by
  apply row_coverage_of_columns directData pair2222 columns001
    (by rw [pair_query2222.xor, columns_query001])
    ⟨19, by decide⟩
  exact pair_query2222.decode

theorem row_a056_c066 : integerRowAt 56 66 = true := by
  exact integerRowAt_of_checked 56 66 (by decide) checked_row2222

theorem coverage_a056_c066 : pairCoverageAt 56 66 = true := by
  exact pairCoverageAt_of_checked 56 66 (by decide) coverage_row2222

theorem rowsAt056 (c : CoeffIndex) : integerRowAt 56 c = true := by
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
  · rfl
  · exact row_a056_c056
  · exact row_a056_c057
  · exact row_a056_c058
  · exact row_a056_c059
  · exact row_a056_c060
  · exact row_a056_c061
  · exact row_a056_c062
  · exact row_a056_c063
  · exact row_a056_c064
  · exact row_a056_c065
  · exact row_a056_c066

theorem rowsFirst056 : allFin 67 (integerRowAt 56) = true :=
  allFin_complete 67 _ rowsAt056

theorem coverageAt056 (c : CoeffIndex) : pairCoverageAt 56 c = true := by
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
  · rfl
  · exact coverage_a056_c056
  · exact coverage_a056_c057
  · exact coverage_a056_c058
  · exact coverage_a056_c059
  · exact coverage_a056_c060
  · exact coverage_a056_c061
  · exact coverage_a056_c062
  · exact coverage_a056_c063
  · exact coverage_a056_c064
  · exact coverage_a056_c065
  · exact coverage_a056_c066

theorem coverageFirst056 : allFin 67 (pairCoverageAt 56) = true :=
  allFin_complete 67 _ coverageAt056

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
