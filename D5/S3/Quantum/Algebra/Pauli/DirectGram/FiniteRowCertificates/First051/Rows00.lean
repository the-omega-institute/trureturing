/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/Rows00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a051_c051 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/Rows00.row_a051_c051
   digest: Exact row_a051_c051 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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

theorem checked_row2142 :
    checkIntSupportedRow integerGrams directData pair2142 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2142.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2142_0000
  · exact coefficient_2142_0067
  · exact coefficient_2142_0133
  · exact coefficient_2142_0198
  · exact coefficient_2142_0262
  · exact coefficient_2142_0325
  · exact coefficient_2142_0387
  · exact coefficient_2142_0448
  · exact coefficient_2142_0508
  · exact coefficient_2142_0567
  · exact coefficient_2142_0625
  · exact coefficient_2142_0682
  · exact coefficient_2142_0738
  · exact coefficient_2142_0793
  · exact coefficient_2142_0847
  · exact coefficient_2142_0900
  · exact coefficient_2142_0952
  · exact coefficient_2142_1003
  · exact coefficient_2142_1053
  · exact coefficient_2142_1102
  · exact coefficient_2142_1150
  · exact coefficient_2142_1197
  · exact coefficient_2142_1243
  · exact coefficient_2142_1288
  · exact coefficient_2142_1332
  · exact coefficient_2142_1375
  · exact coefficient_2142_1417
  · exact coefficient_2142_1458
  · exact coefficient_2142_1498
  · exact coefficient_2142_1537
  · exact coefficient_2142_1575
  · exact coefficient_2142_1612
  · exact coefficient_2142_1648
  · exact coefficient_2142_1683
  · exact coefficient_2142_1717
  · exact coefficient_2142_1750
  · exact coefficient_2142_1782
  · exact coefficient_2142_1813
  · exact coefficient_2142_1843
  · exact coefficient_2142_1872
  · exact coefficient_2142_1900
  · exact coefficient_2142_1927
  · exact coefficient_2142_1953
  · exact coefficient_2142_1978
  · exact coefficient_2142_2002
  · exact coefficient_2142_2025
  · exact coefficient_2142_2047
  · exact coefficient_2142_2068
  · exact coefficient_2142_2088
  · exact coefficient_2142_2107
  · exact coefficient_2142_2125
  · exact coefficient_2142_2142
  · exact coefficient_2142_2158
  · exact coefficient_2142_2173
  · exact coefficient_2142_2187
  · exact coefficient_2142_2200
  · exact coefficient_2142_2212
  · exact coefficient_2142_2223
  · exact coefficient_2142_2233
  · exact coefficient_2142_2242
  · exact coefficient_2142_2250
  · exact coefficient_2142_2257
  · exact coefficient_2142_2263
  · exact coefficient_2142_2268
  · exact coefficient_2142_2272
  · exact coefficient_2142_2275
  · exact coefficient_2142_2277

theorem coverage_row2142 :
    checkPairCoverage directData pair2142 = true := by
  apply row_coverage_of_columns directData pair2142 columns000
    (by rw [pair_query2142.xor, columns_query000])
    ⟨51, by decide⟩
  exact pair_query2142.decode

theorem row_a051_c051 : integerRowAt 51 51 = true := by
  exact integerRowAt_of_checked 51 51 (by decide) checked_row2142

theorem coverage_a051_c051 : pairCoverageAt 51 51 = true := by
  exact pairCoverageAt_of_checked 51 51 (by decide) coverage_row2142

theorem checked_row2143 :
    checkIntSupportedRow integerGrams directData pair2143 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2143.xor, columns_query064, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2143_0012
  · exact coefficient_2143_0079
  · exact coefficient_2143_0145
  · exact coefficient_2143_0210
  · exact coefficient_2143_0266
  · exact coefficient_2143_0329
  · exact coefficient_2143_0391
  · exact coefficient_2143_0452
  · exact coefficient_2143_0958
  · exact coefficient_2143_1151
  · exact coefficient_2143_1294
  · exact coefficient_2143_1459
  · exact coefficient_2143_1581
  · exact coefficient_2143_1718
  · exact coefficient_2143_1819
  · exact coefficient_2143_1928
  · exact coefficient_2143_2074
  · exact coefficient_2143_2143
  · exact coefficient_2143_2229
  · exact coefficient_2143_2258

theorem coverage_row2143 :
    checkPairCoverage directData pair2143 = true := by
  apply row_coverage_of_columns directData pair2143 columns064
    (by rw [pair_query2143.xor, columns_query064])
    ⟨17, by decide⟩
  exact pair_query2143.decode

theorem row_a051_c052 : integerRowAt 51 52 = true := by
  exact integerRowAt_of_checked 51 52 (by decide) checked_row2143

theorem coverage_a051_c052 : pairCoverageAt 51 52 = true := by
  exact pairCoverageAt_of_checked 51 52 (by decide) coverage_row2143

theorem checked_row2144 :
    checkIntSupportedRow integerGrams directData pair2144 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2144.xor, columns_query068, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2144_0008
  · exact coefficient_2144_0075
  · exact coefficient_2144_0141
  · exact coefficient_2144_0206
  · exact coefficient_2144_0270
  · exact coefficient_2144_0333
  · exact coefficient_2144_0395
  · exact coefficient_2144_0456
  · exact coefficient_2144_0957
  · exact coefficient_2144_1152
  · exact coefficient_2144_1293
  · exact coefficient_2144_1460
  · exact coefficient_2144_1580
  · exact coefficient_2144_1719
  · exact coefficient_2144_1818
  · exact coefficient_2144_1929
  · exact coefficient_2144_2073
  · exact coefficient_2144_2144
  · exact coefficient_2144_2228
  · exact coefficient_2144_2259

theorem coverage_row2144 :
    checkPairCoverage directData pair2144 = true := by
  apply row_coverage_of_columns directData pair2144 columns068
    (by rw [pair_query2144.xor, columns_query068])
    ⟨17, by decide⟩
  exact pair_query2144.decode

theorem row_a051_c053 : integerRowAt 51 53 = true := by
  exact integerRowAt_of_checked 51 53 (by decide) checked_row2144

theorem coverage_a051_c053 : pairCoverageAt 51 53 = true := by
  exact pairCoverageAt_of_checked 51 53 (by decide) coverage_row2144

theorem checked_row2145 :
    checkIntSupportedRow integerGrams directData pair2145 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2145.xor, columns_query006, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2145_0020
  · exact coefficient_2145_0274
  · exact coefficient_2145_0337
  · exact coefficient_2145_0399
  · exact coefficient_2145_0460
  · exact coefficient_2145_0522
  · exact coefficient_2145_0747
  · exact coefficient_2145_1299
  · exact coefficient_2145_1461
  · exact coefficient_2145_1506
  · exact coefficient_2145_1543
  · exact coefficient_2145_1930
  · exact coefficient_2145_2145
  · exact coefficient_2145_2260

theorem coverage_row2145 :
    checkPairCoverage directData pair2145 = true := by
  apply row_coverage_of_columns directData pair2145 columns006
    (by rw [pair_query2145.xor, columns_query006])
    ⟨12, by decide⟩
  exact pair_query2145.decode

theorem row_a051_c054 : integerRowAt 51 54 = true := by
  exact integerRowAt_of_checked 51 54 (by decide) checked_row2145

theorem coverage_a051_c054 : pairCoverageAt 51 54 = true := by
  exact pairCoverageAt_of_checked 51 54 (by decide) coverage_row2145

theorem checked_row2146 :
    checkIntSupportedRow integerGrams directData pair2146 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2146.xor, columns_query038, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2146_0027
  · exact coefficient_2146_0281
  · exact coefficient_2146_0344
  · exact coefficient_2146_0406
  · exact coefficient_2146_0467
  · exact coefficient_2146_0529
  · exact coefficient_2146_0754
  · exact coefficient_2146_0970
  · exact coefficient_2146_1160
  · exact coefficient_2146_1212
  · exact coefficient_2146_1256
  · exact coefficient_2146_1931
  · exact coefficient_2146_2146
  · exact coefficient_2146_2261

theorem coverage_row2146 :
    checkPairCoverage directData pair2146 = true := by
  apply row_coverage_of_columns directData pair2146 columns038
    (by rw [pair_query2146.xor, columns_query038])
    ⟨12, by decide⟩
  exact pair_query2146.decode

theorem row_a051_c055 : integerRowAt 51 55 = true := by
  exact integerRowAt_of_checked 51 55 (by decide) checked_row2146

theorem coverage_a051_c055 : pairCoverageAt 51 55 = true := by
  exact pairCoverageAt_of_checked 51 55 (by decide) coverage_row2146

theorem checked_row2147 :
    checkIntSupportedRow integerGrams directData pair2147 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2147.xor, columns_query036, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2147_0034
  · exact coefficient_2147_0288
  · exact coefficient_2147_0351
  · exact coefficient_2147_0413
  · exact coefficient_2147_0474
  · exact coefficient_2147_0536
  · exact coefficient_2147_0761
  · exact coefficient_2147_0963
  · exact coefficient_2147_1153
  · exact coefficient_2147_1205
  · exact coefficient_2147_1249
  · exact coefficient_2147_1932
  · exact coefficient_2147_2147
  · exact coefficient_2147_2262

theorem coverage_row2147 :
    checkPairCoverage directData pair2147 = true := by
  apply row_coverage_of_columns directData pair2147 columns036
    (by rw [pair_query2147.xor, columns_query036])
    ⟨12, by decide⟩
  exact pair_query2147.decode

theorem row_a051_c056 : integerRowAt 51 56 = true := by
  exact integerRowAt_of_checked 51 56 (by decide) checked_row2147

theorem coverage_a051_c056 : pairCoverageAt 51 56 = true := by
  exact pairCoverageAt_of_checked 51 56 (by decide) coverage_row2147

theorem checked_row2148 :
    checkIntSupportedRow integerGrams directData pair2148 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2148.xor, columns_query005, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2148_0041
  · exact coefficient_2148_0295
  · exact coefficient_2148_0358
  · exact coefficient_2148_0420
  · exact coefficient_2148_0481
  · exact coefficient_2148_0543
  · exact coefficient_2148_0768
  · exact coefficient_2148_1174
  · exact coefficient_2148_1476
  · exact coefficient_2148_1729
  · exact coefficient_2148_2082
  · exact coefficient_2148_2148
  · exact coefficient_2148_2169
  · exact coefficient_2148_2182

theorem coverage_row2148 :
    checkPairCoverage directData pair2148 = true := by
  apply row_coverage_of_columns directData pair2148 columns005
    (by rw [pair_query2148.xor, columns_query005])
    ⟨11, by decide⟩
  exact pair_query2148.decode

theorem row_a051_c057 : integerRowAt 51 57 = true := by
  exact integerRowAt_of_checked 51 57 (by decide) checked_row2148

theorem coverage_a051_c057 : pairCoverageAt 51 57 = true := by
  exact pairCoverageAt_of_checked 51 57 (by decide) coverage_row2148

theorem checked_row2149 :
    checkIntSupportedRow integerGrams directData pair2149 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2149.xor, columns_query013, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2149_0107
  · exact coefficient_2149_0296
  · exact coefficient_2149_0357
  · exact coefficient_2149_0421
  · exact coefficient_2149_0480
  · exact coefficient_2149_0601
  · exact coefficient_2149_0822
  · exact coefficient_2149_2101
  · exact coefficient_2149_2149

theorem coverage_row2149 :
    checkPairCoverage directData pair2149 = true := by
  apply row_coverage_of_columns directData pair2149 columns013
    (by rw [pair_query2149.xor, columns_query013])
    ⟨8, by decide⟩
  exact pair_query2149.decode

theorem row_a051_c058 : integerRowAt 51 58 = true := by
  exact integerRowAt_of_checked 51 58 (by decide) checked_row2149

theorem coverage_a051_c058 : pairCoverageAt 51 58 = true := by
  exact pairCoverageAt_of_checked 51 58 (by decide) coverage_row2149

theorem checked_row2150 :
    checkIntSupportedRow integerGrams directData pair2150 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2150.xor, columns_query141, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2150_0172
  · exact coefficient_2150_0297
  · exact coefficient_2150_0360
  · exact coefficient_2150_0418
  · exact coefficient_2150_0479
  · exact coefficient_2150_0658
  · exact coefficient_2150_0875
  · exact coefficient_2150_2119
  · exact coefficient_2150_2150

theorem coverage_row2150 :
    checkPairCoverage directData pair2150 = true := by
  apply row_coverage_of_columns directData pair2150 columns141
    (by rw [pair_query2150.xor, columns_query141])
    ⟨8, by decide⟩
  exact pair_query2150.decode

theorem row_a051_c059 : integerRowAt 51 59 = true := by
  exact integerRowAt_of_checked 51 59 (by decide) checked_row2150

theorem coverage_a051_c059 : pairCoverageAt 51 59 = true := by
  exact pairCoverageAt_of_checked 51 59 (by decide) coverage_row2150

theorem checked_row2151 :
    checkIntSupportedRow integerGrams directData pair2151 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2151.xor, columns_query133, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2151_0236
  · exact coefficient_2151_0298
  · exact coefficient_2151_0359
  · exact coefficient_2151_0419
  · exact coefficient_2151_0478
  · exact coefficient_2151_0714
  · exact coefficient_2151_0927
  · exact coefficient_2151_2136
  · exact coefficient_2151_2151

theorem coverage_row2151 :
    checkPairCoverage directData pair2151 = true := by
  apply row_coverage_of_columns directData pair2151 columns133
    (by rw [pair_query2151.xor, columns_query133])
    ⟨8, by decide⟩
  exact pair_query2151.decode

theorem row_a051_c060 : integerRowAt 51 60 = true := by
  exact integerRowAt_of_checked 51 60 (by decide) checked_row2151

theorem coverage_a051_c060 : pairCoverageAt 51 60 = true := by
  exact pairCoverageAt_of_checked 51 60 (by decide) coverage_row2151

theorem checked_row2152 :
    checkIntSupportedRow integerGrams directData pair2152 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2152.xor, columns_query001, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2152_0037
  · exact coefficient_2152_0104
  · exact coefficient_2152_0170
  · exact coefficient_2152_0235
  · exact coefficient_2152_0299
  · exact coefficient_2152_0542
  · exact coefficient_2152_0769
  · exact coefficient_2152_0980
  · exact coefficient_2152_1310
  · exact coefficient_2152_1591
  · exact coefficient_2152_2078
  · exact coefficient_2152_2098
  · exact coefficient_2152_2117
  · exact coefficient_2152_2135
  · exact coefficient_2152_2152
  · exact coefficient_2152_2168
  · exact coefficient_2152_2183
  · exact coefficient_2152_2197
  · exact coefficient_2152_2210
  · exact coefficient_2152_2222

theorem coverage_row2152 :
    checkPairCoverage directData pair2152 = true := by
  apply row_coverage_of_columns directData pair2152 columns001
    (by rw [pair_query2152.xor, columns_query001])
    ⟨14, by decide⟩
  exact pair_query2152.decode

theorem row_a051_c061 : integerRowAt 51 61 = true := by
  exact integerRowAt_of_checked 51 61 (by decide) checked_row2152

theorem coverage_a051_c061 : pairCoverageAt 51 61 = true := by
  exact pairCoverageAt_of_checked 51 61 (by decide) coverage_row2152

theorem checked_row2153 :
    checkIntSupportedRow integerGrams directData pair2153 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2153.xor, columns_query065, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2153_0043
  · exact coefficient_2153_0300
  · exact coefficient_2153_0541
  · exact coefficient_2153_0763
  · exact coefficient_2153_0818
  · exact coefficient_2153_0872
  · exact coefficient_2153_0925
  · exact coefficient_2153_1265
  · exact coefficient_2153_1553
  · exact coefficient_2153_1792
  · exact coefficient_2153_2084
  · exact coefficient_2153_2153
  · exact coefficient_2153_2167
  · exact coefficient_2153_2177

theorem coverage_row2153 :
    checkPairCoverage directData pair2153 = true := by
  apply row_coverage_of_columns directData pair2153 columns065
    (by rw [pair_query2153.xor, columns_query065])
    ⟨11, by decide⟩
  exact pair_query2153.decode

theorem row_a051_c062 : integerRowAt 51 62 = true := by
  exact integerRowAt_of_checked 51 62 (by decide) checked_row2153

theorem coverage_a051_c062 : pairCoverageAt 51 62 = true := by
  exact pairCoverageAt_of_checked 51 62 (by decide) coverage_row2153

theorem checked_row2154 :
    checkIntSupportedRow integerGrams directData pair2154 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2154.xor, columns_query069, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2154_0042
  · exact coefficient_2154_0301
  · exact coefficient_2154_0537
  · exact coefficient_2154_0596
  · exact coefficient_2154_0654
  · exact coefficient_2154_0711
  · exact coefficient_2154_0767
  · exact coefficient_2154_1220
  · exact coefficient_2154_1515
  · exact coefficient_2154_1761
  · exact coefficient_2154_2083
  · exact coefficient_2154_2154
  · exact coefficient_2154_2163
  · exact coefficient_2154_2181

theorem coverage_row2154 :
    checkPairCoverage directData pair2154 = true := by
  apply row_coverage_of_columns directData pair2154 columns069
    (by rw [pair_query2154.xor, columns_query069])
    ⟨11, by decide⟩
  exact pair_query2154.decode

theorem row_a051_c063 : integerRowAt 51 63 = true := by
  exact integerRowAt_of_checked 51 63 (by decide) checked_row2154

theorem coverage_a051_c063 : pairCoverageAt 51 63 = true := by
  exact pairCoverageAt_of_checked 51 63 (by decide) coverage_row2154

theorem checked_row2155 :
    checkIntSupportedRow integerGrams directData pair2155 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2155.xor, columns_query007, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2155_0302
  · exact coefficient_2155_0977
  · exact coefficient_2155_1167
  · exact coefficient_2155_1219
  · exact coefficient_2155_1263
  · exact coefficient_2155_1477
  · exact coefficient_2155_1728
  · exact coefficient_2155_2155
  · exact coefficient_2155_2194

theorem coverage_row2155 :
    checkPairCoverage directData pair2155 = true := by
  apply row_coverage_of_columns directData pair2155 columns007
    (by rw [pair_query2155.xor, columns_query007])
    ⟨7, by decide⟩
  exact pair_query2155.decode

theorem row_a051_c064 : integerRowAt 51 64 = true := by
  exact integerRowAt_of_checked 51 64 (by decide) checked_row2155

theorem coverage_a051_c064 : pairCoverageAt 51 64 = true := by
  exact pairCoverageAt_of_checked 51 64 (by decide) coverage_row2155

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
