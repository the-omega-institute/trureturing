/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First054
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst054 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First054.rowsFirst054
   digest: Exact rowsFirst054 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First054.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2187 :
    checkIntSupportedRow integerGrams directData pair2187 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2187.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2187_0000
  · exact coefficient_2187_0067
  · exact coefficient_2187_0133
  · exact coefficient_2187_0198
  · exact coefficient_2187_0262
  · exact coefficient_2187_0325
  · exact coefficient_2187_0387
  · exact coefficient_2187_0448
  · exact coefficient_2187_0508
  · exact coefficient_2187_0567
  · exact coefficient_2187_0625
  · exact coefficient_2187_0682
  · exact coefficient_2187_0738
  · exact coefficient_2187_0793
  · exact coefficient_2187_0847
  · exact coefficient_2187_0900
  · exact coefficient_2187_0952
  · exact coefficient_2187_1003
  · exact coefficient_2187_1053
  · exact coefficient_2187_1102
  · exact coefficient_2187_1150
  · exact coefficient_2187_1197
  · exact coefficient_2187_1243
  · exact coefficient_2187_1288
  · exact coefficient_2187_1332
  · exact coefficient_2187_1375
  · exact coefficient_2187_1417
  · exact coefficient_2187_1458
  · exact coefficient_2187_1498
  · exact coefficient_2187_1537
  · exact coefficient_2187_1575
  · exact coefficient_2187_1612
  · exact coefficient_2187_1648
  · exact coefficient_2187_1683
  · exact coefficient_2187_1717
  · exact coefficient_2187_1750
  · exact coefficient_2187_1782
  · exact coefficient_2187_1813
  · exact coefficient_2187_1843
  · exact coefficient_2187_1872
  · exact coefficient_2187_1900
  · exact coefficient_2187_1927
  · exact coefficient_2187_1953
  · exact coefficient_2187_1978
  · exact coefficient_2187_2002
  · exact coefficient_2187_2025
  · exact coefficient_2187_2047
  · exact coefficient_2187_2068
  · exact coefficient_2187_2088
  · exact coefficient_2187_2107
  · exact coefficient_2187_2125
  · exact coefficient_2187_2142
  · exact coefficient_2187_2158
  · exact coefficient_2187_2173
  · exact coefficient_2187_2187
  · exact coefficient_2187_2200
  · exact coefficient_2187_2212
  · exact coefficient_2187_2223
  · exact coefficient_2187_2233
  · exact coefficient_2187_2242
  · exact coefficient_2187_2250
  · exact coefficient_2187_2257
  · exact coefficient_2187_2263
  · exact coefficient_2187_2268
  · exact coefficient_2187_2272
  · exact coefficient_2187_2275
  · exact coefficient_2187_2277

theorem coverage_row2187 :
    checkPairCoverage directData pair2187 = true := by
  apply row_coverage_of_columns directData pair2187 columns000
    (by rw [pair_query2187.xor, columns_query000])
    ⟨54, by decide⟩
  exact pair_query2187.decode

theorem row_a054_c054 : integerRowAt 54 54 = true := by
  exact integerRowAt_of_checked 54 54 (by decide) checked_row2187

theorem coverage_a054_c054 : pairCoverageAt 54 54 = true := by
  exact pairCoverageAt_of_checked 54 54 (by decide) coverage_row2187

theorem checked_row2188 :
    checkIntSupportedRow integerGrams directData pair2188 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2188.xor, columns_query032, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2188_0030
  · exact coefficient_2188_0097
  · exact coefficient_2188_0163
  · exact coefficient_2188_0228
  · exact coefficient_2188_0292
  · exact coefficient_2188_0535
  · exact coefficient_2188_0762
  · exact coefficient_2188_0959
  · exact coefficient_2188_1010
  · exact coefficient_2188_1060
  · exact coefficient_2188_1109
  · exact coefficient_2188_1157
  · exact coefficient_2188_1204
  · exact coefficient_2188_1250
  · exact coefficient_2188_1822
  · exact coefficient_2188_2003
  · exact coefficient_2188_2077
  · exact coefficient_2188_2188
  · exact coefficient_2188_2232
  · exact coefficient_2188_2273

theorem coverage_row2188 :
    checkPairCoverage directData pair2188 = true := by
  apply row_coverage_of_columns directData pair2188 columns032
    (by rw [pair_query2188.xor, columns_query032])
    ⟨17, by decide⟩
  exact pair_query2188.decode

theorem row_a054_c055 : integerRowAt 54 55 = true := by
  exact integerRowAt_of_checked 54 55 (by decide) checked_row2188

theorem coverage_a054_c055 : pairCoverageAt 54 55 = true := by
  exact pairCoverageAt_of_checked 54 55 (by decide) coverage_row2188

theorem checked_row2189 :
    checkIntSupportedRow integerGrams directData pair2189 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2189.xor, columns_query034, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2189_0023
  · exact coefficient_2189_0090
  · exact coefficient_2189_0156
  · exact coefficient_2189_0221
  · exact coefficient_2189_0285
  · exact coefficient_2189_0528
  · exact coefficient_2189_0755
  · exact coefficient_2189_0966
  · exact coefficient_2189_1017
  · exact coefficient_2189_1067
  · exact coefficient_2189_1116
  · exact coefficient_2189_1164
  · exact coefficient_2189_1211
  · exact coefficient_2189_1257
  · exact coefficient_2189_1821
  · exact coefficient_2189_2004
  · exact coefficient_2189_2076
  · exact coefficient_2189_2189
  · exact coefficient_2189_2231
  · exact coefficient_2189_2274

theorem coverage_row2189 :
    checkPairCoverage directData pair2189 = true := by
  apply row_coverage_of_columns directData pair2189 columns034
    (by rw [pair_query2189.xor, columns_query034])
    ⟨17, by decide⟩
  exact pair_query2189.decode

theorem row_a054_c056 : integerRowAt 54 56 = true := by
  exact integerRowAt_of_checked 54 56 (by decide) checked_row2189

theorem coverage_a054_c056 : pairCoverageAt 54 56 = true := by
  exact pairCoverageAt_of_checked 54 56 (by decide) coverage_row2189

theorem checked_row2190 :
    checkIntSupportedRow integerGrams directData pair2190 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2190.xor, columns_query003, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2190_0044
  · exact coefficient_2190_0973
  · exact coefficient_2190_1024
  · exact coefficient_2190_1074
  · exact coefficient_2190_1123
  · exact coefficient_2190_1171
  · exact coefficient_2190_1218
  · exact coefficient_2190_1264
  · exact coefficient_2190_1311
  · exact coefficient_2190_1590
  · exact coefficient_2190_2085
  · exact coefficient_2190_2190
  · exact coefficient_2190_2211
  · exact coefficient_2190_2221

theorem coverage_row2190 :
    checkPairCoverage directData pair2190 = true := by
  apply row_coverage_of_columns directData pair2190 columns003
    (by rw [pair_query2190.xor, columns_query003])
    ⟨11, by decide⟩
  exact pair_query2190.decode

theorem row_a054_c057 : integerRowAt 54 57 = true := by
  exact integerRowAt_of_checked 54 57 (by decide) checked_row2190

theorem coverage_a054_c057 : pairCoverageAt 54 57 = true := by
  exact pairCoverageAt_of_checked 54 57 (by decide) coverage_row2190

theorem checked_row2191 :
    checkIntSupportedRow integerGrams directData pair2191 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2191.xor, columns_query011, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2191_0110
  · exact coefficient_2191_0974
  · exact coefficient_2191_1023
  · exact coefficient_2191_1075
  · exact coefficient_2191_1122
  · exact coefficient_2191_1354
  · exact coefficient_2191_1626
  · exact coefficient_2191_2104
  · exact coefficient_2191_2191

theorem coverage_row2191 :
    checkPairCoverage directData pair2191 = true := by
  apply row_coverage_of_columns directData pair2191 columns011
    (by rw [pair_query2191.xor, columns_query011])
    ⟨8, by decide⟩
  exact pair_query2191.decode

theorem row_a054_c058 : integerRowAt 54 58 = true := by
  exact integerRowAt_of_checked 54 58 (by decide) checked_row2191

theorem coverage_a054_c058 : pairCoverageAt 54 58 = true := by
  exact pairCoverageAt_of_checked 54 58 (by decide) coverage_row2191

theorem checked_row2192 :
    checkIntSupportedRow integerGrams directData pair2192 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2192.xor, columns_query139, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2192_0175
  · exact coefficient_2192_0975
  · exact coefficient_2192_1026
  · exact coefficient_2192_1072
  · exact coefficient_2192_1121
  · exact coefficient_2192_1396
  · exact coefficient_2192_1661
  · exact coefficient_2192_2122
  · exact coefficient_2192_2192

theorem coverage_row2192 :
    checkPairCoverage directData pair2192 = true := by
  apply row_coverage_of_columns directData pair2192 columns139
    (by rw [pair_query2192.xor, columns_query139])
    ⟨8, by decide⟩
  exact pair_query2192.decode

theorem row_a054_c059 : integerRowAt 54 59 = true := by
  exact integerRowAt_of_checked 54 59 (by decide) checked_row2192

theorem coverage_a054_c059 : pairCoverageAt 54 59 = true := by
  exact pairCoverageAt_of_checked 54 59 (by decide) coverage_row2192

theorem checked_row2193 :
    checkIntSupportedRow integerGrams directData pair2193 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2193.xor, columns_query131, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2193_0239
  · exact coefficient_2193_0976
  · exact coefficient_2193_1025
  · exact coefficient_2193_1073
  · exact coefficient_2193_1120
  · exact coefficient_2193_1437
  · exact coefficient_2193_1695
  · exact coefficient_2193_2139
  · exact coefficient_2193_2193

theorem coverage_row2193 :
    checkPairCoverage directData pair2193 = true := by
  apply row_coverage_of_columns directData pair2193 columns131
    (by rw [pair_query2193.xor, columns_query131])
    ⟨8, by decide⟩
  exact pair_query2193.decode

theorem row_a054_c060 : integerRowAt 54 60 = true := by
  exact integerRowAt_of_checked 54 60 (by decide) checked_row2193

theorem coverage_a054_c060 : pairCoverageAt 54 60 = true := by
  exact pairCoverageAt_of_checked 54 60 (by decide) coverage_row2193

theorem checked_row2194 :
    checkIntSupportedRow integerGrams directData pair2194 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2194.xor, columns_query007, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2194_0302
  · exact coefficient_2194_0977
  · exact coefficient_2194_1167
  · exact coefficient_2194_1219
  · exact coefficient_2194_1263
  · exact coefficient_2194_1477
  · exact coefficient_2194_1728
  · exact coefficient_2194_2155
  · exact coefficient_2194_2194

theorem coverage_row2194 :
    checkPairCoverage directData pair2194 = true := by
  apply row_coverage_of_columns directData pair2194 columns007
    (by rw [pair_query2194.xor, columns_query007])
    ⟨8, by decide⟩
  exact pair_query2194.decode

theorem row_a054_c061 : integerRowAt 54 61 = true := by
  exact integerRowAt_of_checked 54 61 (by decide) checked_row2194

theorem coverage_a054_c061 : pairCoverageAt 54 61 = true := by
  exact pairCoverageAt_of_checked 54 61 (by decide) coverage_row2194

theorem checked_row2195 :
    checkIntSupportedRow integerGrams directData pair2195 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2195.xor, columns_query071, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2195_0544
  · exact coefficient_2195_0978
  · exact coefficient_2195_1173
  · exact coefficient_2195_1213
  · exact coefficient_2195_1262
  · exact coefficient_2195_1516
  · exact coefficient_2195_1760
  · exact coefficient_2195_2170
  · exact coefficient_2195_2195

theorem coverage_row2195 :
    checkPairCoverage directData pair2195 = true := by
  apply row_coverage_of_columns directData pair2195 columns071
    (by rw [pair_query2195.xor, columns_query071])
    ⟨8, by decide⟩
  exact pair_query2195.decode

theorem row_a054_c062 : integerRowAt 54 62 = true := by
  exact integerRowAt_of_checked 54 62 (by decide) checked_row2195

theorem coverage_a054_c062 : pairCoverageAt 54 62 = true := by
  exact pairCoverageAt_of_checked 54 62 (by decide) coverage_row2195

theorem checked_row2196 :
    checkIntSupportedRow integerGrams directData pair2196 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2196.xor, columns_query067, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2196_0770
  · exact coefficient_2196_0979
  · exact coefficient_2196_1172
  · exact coefficient_2196_1217
  · exact coefficient_2196_1258
  · exact coefficient_2196_1554
  · exact coefficient_2196_1791
  · exact coefficient_2196_2184
  · exact coefficient_2196_2196

theorem coverage_row2196 :
    checkPairCoverage directData pair2196 = true := by
  apply row_coverage_of_columns directData pair2196 columns067
    (by rw [pair_query2196.xor, columns_query067])
    ⟨8, by decide⟩
  exact pair_query2196.decode

theorem row_a054_c063 : integerRowAt 54 63 = true := by
  exact integerRowAt_of_checked 54 63 (by decide) checked_row2196

theorem coverage_a054_c063 : pairCoverageAt 54 63 = true := by
  exact pairCoverageAt_of_checked 54 63 (by decide) coverage_row2196

theorem checked_row2197 :
    checkIntSupportedRow integerGrams directData pair2197 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2197.xor, columns_query001, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2197_0037
  · exact coefficient_2197_0104
  · exact coefficient_2197_0170
  · exact coefficient_2197_0235
  · exact coefficient_2197_0299
  · exact coefficient_2197_0542
  · exact coefficient_2197_0769
  · exact coefficient_2197_0980
  · exact coefficient_2197_1310
  · exact coefficient_2197_1591
  · exact coefficient_2197_2078
  · exact coefficient_2197_2098
  · exact coefficient_2197_2117
  · exact coefficient_2197_2135
  · exact coefficient_2197_2152
  · exact coefficient_2197_2168
  · exact coefficient_2197_2183
  · exact coefficient_2197_2197
  · exact coefficient_2197_2210
  · exact coefficient_2197_2222

theorem coverage_row2197 :
    checkPairCoverage directData pair2197 = true := by
  apply row_coverage_of_columns directData pair2197 columns001
    (by rw [pair_query2197.xor, columns_query001])
    ⟨17, by decide⟩
  exact pair_query2197.decode

theorem row_a054_c064 : integerRowAt 54 64 = true := by
  exact integerRowAt_of_checked 54 64 (by decide) checked_row2197

theorem coverage_a054_c064 : pairCoverageAt 54 64 = true := by
  exact pairCoverageAt_of_checked 54 64 (by decide) coverage_row2197

theorem checked_row2198 :
    checkIntSupportedRow integerGrams directData pair2198 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2198.xor, columns_query033, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2198_0046
  · exact coefficient_2198_0981
  · exact coefficient_2198_1309
  · exact coefficient_2198_1582
  · exact coefficient_2198_1619
  · exact coefficient_2198_1655
  · exact coefficient_2198_1690
  · exact coefficient_2198_1724
  · exact coefficient_2198_1757
  · exact coefficient_2198_1789
  · exact coefficient_2198_2087
  · exact coefficient_2198_2198
  · exact coefficient_2198_2209
  · exact coefficient_2198_2213

theorem coverage_row2198 :
    checkPairCoverage directData pair2198 = true := by
  apply row_coverage_of_columns directData pair2198 columns033
    (by rw [pair_query2198.xor, columns_query033])
    ⟨11, by decide⟩
  exact pair_query2198.decode

theorem row_a054_c065 : integerRowAt 54 65 = true := by
  exact integerRowAt_of_checked 54 65 (by decide) checked_row2198

theorem coverage_a054_c065 : pairCoverageAt 54 65 = true := by
  exact pairCoverageAt_of_checked 54 65 (by decide) coverage_row2198

theorem checked_row2199 :
    checkIntSupportedRow integerGrams directData pair2199 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2199.xor, columns_query035, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2199_0045
  · exact coefficient_2199_0982
  · exact coefficient_2199_1302
  · exact coefficient_2199_1346
  · exact coefficient_2199_1389
  · exact coefficient_2199_1431
  · exact coefficient_2199_1472
  · exact coefficient_2199_1512
  · exact coefficient_2199_1551
  · exact coefficient_2199_1589
  · exact coefficient_2199_2086
  · exact coefficient_2199_2199
  · exact coefficient_2199_2202
  · exact coefficient_2199_2220

theorem coverage_row2199 :
    checkPairCoverage directData pair2199 = true := by
  apply row_coverage_of_columns directData pair2199 columns035
    (by rw [pair_query2199.xor, columns_query035])
    ⟨11, by decide⟩
  exact pair_query2199.decode

theorem row_a054_c066 : integerRowAt 54 66 = true := by
  exact integerRowAt_of_checked 54 66 (by decide) checked_row2199

theorem coverage_a054_c066 : pairCoverageAt 54 66 = true := by
  exact pairCoverageAt_of_checked 54 66 (by decide) coverage_row2199

theorem rowsAt054 (c : CoeffIndex) : integerRowAt 54 c = true := by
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
  · exact row_a054_c054
  · exact row_a054_c055
  · exact row_a054_c056
  · exact row_a054_c057
  · exact row_a054_c058
  · exact row_a054_c059
  · exact row_a054_c060
  · exact row_a054_c061
  · exact row_a054_c062
  · exact row_a054_c063
  · exact row_a054_c064
  · exact row_a054_c065
  · exact row_a054_c066

theorem rowsFirst054 : allFin 67 (integerRowAt 54) = true :=
  allFin_complete 67 _ rowsAt054

theorem coverageAt054 (c : CoeffIndex) : pairCoverageAt 54 c = true := by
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
  · exact coverage_a054_c054
  · exact coverage_a054_c055
  · exact coverage_a054_c056
  · exact coverage_a054_c057
  · exact coverage_a054_c058
  · exact coverage_a054_c059
  · exact coverage_a054_c060
  · exact coverage_a054_c061
  · exact coverage_a054_c062
  · exact coverage_a054_c063
  · exact coverage_a054_c064
  · exact coverage_a054_c065
  · exact coverage_a054_c066

theorem coverageFirst054 : allFin 67 (pairCoverageAt 54) = true :=
  allFin_complete 67 _ coverageAt054

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
