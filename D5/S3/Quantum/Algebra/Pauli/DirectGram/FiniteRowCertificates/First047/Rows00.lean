/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Rows00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a047_c047 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Rows00.row_a047_c047
   digest: Exact row_a047_c047 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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

theorem checked_row2068 :
    checkIntSupportedRow integerGrams directData pair2068 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2068.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2068_0000
  · exact coefficient_2068_0067
  · exact coefficient_2068_0133
  · exact coefficient_2068_0198
  · exact coefficient_2068_0262
  · exact coefficient_2068_0325
  · exact coefficient_2068_0387
  · exact coefficient_2068_0448
  · exact coefficient_2068_0508
  · exact coefficient_2068_0567
  · exact coefficient_2068_0625
  · exact coefficient_2068_0682
  · exact coefficient_2068_0738
  · exact coefficient_2068_0793
  · exact coefficient_2068_0847
  · exact coefficient_2068_0900
  · exact coefficient_2068_0952
  · exact coefficient_2068_1003
  · exact coefficient_2068_1053
  · exact coefficient_2068_1102
  · exact coefficient_2068_1150
  · exact coefficient_2068_1197
  · exact coefficient_2068_1243
  · exact coefficient_2068_1288
  · exact coefficient_2068_1332
  · exact coefficient_2068_1375
  · exact coefficient_2068_1417
  · exact coefficient_2068_1458
  · exact coefficient_2068_1498
  · exact coefficient_2068_1537
  · exact coefficient_2068_1575
  · exact coefficient_2068_1612
  · exact coefficient_2068_1648
  · exact coefficient_2068_1683
  · exact coefficient_2068_1717
  · exact coefficient_2068_1750
  · exact coefficient_2068_1782
  · exact coefficient_2068_1813
  · exact coefficient_2068_1843
  · exact coefficient_2068_1872
  · exact coefficient_2068_1900
  · exact coefficient_2068_1927
  · exact coefficient_2068_1953
  · exact coefficient_2068_1978
  · exact coefficient_2068_2002
  · exact coefficient_2068_2025
  · exact coefficient_2068_2047
  · exact coefficient_2068_2068
  · exact coefficient_2068_2088
  · exact coefficient_2068_2107
  · exact coefficient_2068_2125
  · exact coefficient_2068_2142
  · exact coefficient_2068_2158
  · exact coefficient_2068_2173
  · exact coefficient_2068_2187
  · exact coefficient_2068_2200
  · exact coefficient_2068_2212
  · exact coefficient_2068_2223
  · exact coefficient_2068_2233
  · exact coefficient_2068_2242
  · exact coefficient_2068_2250
  · exact coefficient_2068_2257
  · exact coefficient_2068_2263
  · exact coefficient_2068_2268
  · exact coefficient_2068_2272
  · exact coefficient_2068_2275
  · exact coefficient_2068_2277

theorem coverage_row2068 :
    checkPairCoverage directData pair2068 = true := by
  apply row_coverage_of_columns directData pair2068 columns000
    (by rw [pair_query2068.xor, columns_query000])
    ⟨47, by decide⟩
  exact pair_query2068.decode

theorem row_a047_c047 : integerRowAt 47 47 = true := by
  exact integerRowAt_of_checked 47 47 (by decide) checked_row2068

theorem coverage_a047_c047 : pairCoverageAt 47 47 = true := by
  exact pairCoverageAt_of_checked 47 47 (by decide) coverage_row2068

theorem checked_row2069 :
    checkIntSupportedRow integerGrams directData pair2069 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2069.xor, columns_query008, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2069_0001
  · exact coefficient_2069_0134
  · exact coefficient_2069_0263
  · exact coefficient_2069_0388
  · exact coefficient_2069_0509
  · exact coefficient_2069_0626
  · exact coefficient_2069_0739
  · exact coefficient_2069_0848
  · exact coefficient_2069_0953
  · exact coefficient_2069_1054
  · exact coefficient_2069_1289
  · exact coefficient_2069_1376
  · exact coefficient_2069_1576
  · exact coefficient_2069_1649
  · exact coefficient_2069_1814
  · exact coefficient_2069_1873
  · exact coefficient_2069_2069
  · exact coefficient_2069_2108
  · exact coefficient_2069_2224
  · exact coefficient_2069_2243

theorem coverage_row2069 :
    checkPairCoverage directData pair2069 = true := by
  apply row_coverage_of_columns directData pair2069 columns008
    (by rw [pair_query2069.xor, columns_query008])
    ⟨16, by decide⟩
  exact pair_query2069.decode

theorem row_a047_c048 : integerRowAt 47 48 = true := by
  exact integerRowAt_of_checked 47 48 (by decide) checked_row2069

theorem coverage_a047_c048 : pairCoverageAt 47 48 = true := by
  exact pairCoverageAt_of_checked 47 48 (by decide) coverage_row2069

theorem checked_row2070 :
    checkIntSupportedRow integerGrams directData pair2070 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2070.xor, columns_query136, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2070_0002
  · exact coefficient_2070_0069
  · exact coefficient_2070_0264
  · exact coefficient_2070_0327
  · exact coefficient_2070_0510
  · exact coefficient_2070_0569
  · exact coefficient_2070_0740
  · exact coefficient_2070_0795
  · exact coefficient_2070_0954
  · exact coefficient_2070_1005
  · exact coefficient_2070_1290
  · exact coefficient_2070_1334
  · exact coefficient_2070_1577
  · exact coefficient_2070_1614
  · exact coefficient_2070_1815
  · exact coefficient_2070_1845
  · exact coefficient_2070_2070
  · exact coefficient_2070_2090
  · exact coefficient_2070_2225
  · exact coefficient_2070_2235

theorem coverage_row2070 :
    checkPairCoverage directData pair2070 = true := by
  apply row_coverage_of_columns directData pair2070 columns136
    (by rw [pair_query2070.xor, columns_query136])
    ⟨16, by decide⟩
  exact pair_query2070.decode

theorem row_a047_c049 : integerRowAt 47 49 = true := by
  exact integerRowAt_of_checked 47 49 (by decide) checked_row2070

theorem coverage_a047_c049 : pairCoverageAt 47 49 = true := by
  exact pairCoverageAt_of_checked 47 49 (by decide) coverage_row2070

theorem checked_row2071 :
    checkIntSupportedRow integerGrams directData pair2071 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2071.xor, columns_query128, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2071_0003
  · exact coefficient_2071_0068
  · exact coefficient_2071_0265
  · exact coefficient_2071_0326
  · exact coefficient_2071_0511
  · exact coefficient_2071_0568
  · exact coefficient_2071_0741
  · exact coefficient_2071_0794
  · exact coefficient_2071_0955
  · exact coefficient_2071_1004
  · exact coefficient_2071_1291
  · exact coefficient_2071_1333
  · exact coefficient_2071_1578
  · exact coefficient_2071_1613
  · exact coefficient_2071_1816
  · exact coefficient_2071_1844
  · exact coefficient_2071_2071
  · exact coefficient_2071_2089
  · exact coefficient_2071_2226
  · exact coefficient_2071_2234

theorem coverage_row2071 :
    checkPairCoverage directData pair2071 = true := by
  apply row_coverage_of_columns directData pair2071 columns128
    (by rw [pair_query2071.xor, columns_query128])
    ⟨16, by decide⟩
  exact pair_query2071.decode

theorem row_a047_c050 : integerRowAt 47 50 = true := by
  exact integerRowAt_of_checked 47 50 (by decide) checked_row2071

theorem coverage_a047_c050 : pairCoverageAt 47 50 = true := by
  exact pairCoverageAt_of_checked 47 50 (by decide) coverage_row2071

theorem checked_row2072 :
    checkIntSupportedRow integerGrams directData pair2072 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2072.xor, columns_query004, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2072_0004
  · exact coefficient_2072_0071
  · exact coefficient_2072_0137
  · exact coefficient_2072_0202
  · exact coefficient_2072_0512
  · exact coefficient_2072_0571
  · exact coefficient_2072_0629
  · exact coefficient_2072_0686
  · exact coefficient_2072_0956
  · exact coefficient_2072_1198
  · exact coefficient_2072_1292
  · exact coefficient_2072_1499
  · exact coefficient_2072_1579
  · exact coefficient_2072_1751
  · exact coefficient_2072_1817
  · exact coefficient_2072_1954
  · exact coefficient_2072_2072
  · exact coefficient_2072_2159
  · exact coefficient_2072_2227
  · exact coefficient_2072_2264

theorem coverage_row2072 :
    checkPairCoverage directData pair2072 = true := by
  apply row_coverage_of_columns directData pair2072 columns004
    (by rw [pair_query2072.xor, columns_query004])
    ⟨16, by decide⟩
  exact pair_query2072.decode

theorem row_a047_c051 : integerRowAt 47 51 = true := by
  exact integerRowAt_of_checked 47 51 (by decide) checked_row2072

theorem coverage_a047_c051 : pairCoverageAt 47 51 = true := by
  exact pairCoverageAt_of_checked 47 51 (by decide) coverage_row2072

theorem checked_row2073 :
    checkIntSupportedRow integerGrams directData pair2073 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2073.xor, columns_query068, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2073_0008
  · exact coefficient_2073_0075
  · exact coefficient_2073_0141
  · exact coefficient_2073_0206
  · exact coefficient_2073_0270
  · exact coefficient_2073_0333
  · exact coefficient_2073_0395
  · exact coefficient_2073_0456
  · exact coefficient_2073_0957
  · exact coefficient_2073_1152
  · exact coefficient_2073_1293
  · exact coefficient_2073_1460
  · exact coefficient_2073_1580
  · exact coefficient_2073_1719
  · exact coefficient_2073_1818
  · exact coefficient_2073_1929
  · exact coefficient_2073_2073
  · exact coefficient_2073_2144
  · exact coefficient_2073_2228
  · exact coefficient_2073_2259

theorem coverage_row2073 :
    checkPairCoverage directData pair2073 = true := by
  apply row_coverage_of_columns directData pair2073 columns068
    (by rw [pair_query2073.xor, columns_query068])
    ⟨16, by decide⟩
  exact pair_query2073.decode

theorem row_a047_c052 : integerRowAt 47 52 = true := by
  exact integerRowAt_of_checked 47 52 (by decide) checked_row2073

theorem coverage_a047_c052 : pairCoverageAt 47 52 = true := by
  exact pairCoverageAt_of_checked 47 52 (by decide) coverage_row2073

theorem checked_row2074 :
    checkIntSupportedRow integerGrams directData pair2074 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2074.xor, columns_query064, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2074_0012
  · exact coefficient_2074_0079
  · exact coefficient_2074_0145
  · exact coefficient_2074_0210
  · exact coefficient_2074_0266
  · exact coefficient_2074_0329
  · exact coefficient_2074_0391
  · exact coefficient_2074_0452
  · exact coefficient_2074_0958
  · exact coefficient_2074_1151
  · exact coefficient_2074_1294
  · exact coefficient_2074_1459
  · exact coefficient_2074_1581
  · exact coefficient_2074_1718
  · exact coefficient_2074_1819
  · exact coefficient_2074_1928
  · exact coefficient_2074_2074
  · exact coefficient_2074_2143
  · exact coefficient_2074_2229
  · exact coefficient_2074_2258

theorem coverage_row2074 :
    checkPairCoverage directData pair2074 = true := by
  apply row_coverage_of_columns directData pair2074 columns064
    (by rw [pair_query2074.xor, columns_query064])
    ⟨16, by decide⟩
  exact pair_query2074.decode

theorem row_a047_c053 : integerRowAt 47 53 = true := by
  exact integerRowAt_of_checked 47 53 (by decide) checked_row2074

theorem coverage_a047_c053 : pairCoverageAt 47 53 = true := by
  exact pairCoverageAt_of_checked 47 53 (by decide) coverage_row2074

theorem checked_row2075 :
    checkIntSupportedRow integerGrams directData pair2075 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2075.xor, columns_query002, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2075_0016
  · exact coefficient_2075_0083
  · exact coefficient_2075_0149
  · exact coefficient_2075_0214
  · exact coefficient_2075_0278
  · exact coefficient_2075_0521
  · exact coefficient_2075_0748
  · exact coefficient_2075_1295
  · exact coefficient_2075_1339
  · exact coefficient_2075_1382
  · exact coefficient_2075_1424
  · exact coefficient_2075_1465
  · exact coefficient_2075_1505
  · exact coefficient_2075_1544
  · exact coefficient_2075_1820
  · exact coefficient_2075_2026
  · exact coefficient_2075_2075
  · exact coefficient_2075_2201
  · exact coefficient_2075_2230
  · exact coefficient_2075_2276

theorem coverage_row2075 :
    checkPairCoverage directData pair2075 = true := by
  apply row_coverage_of_columns directData pair2075 columns002
    (by rw [pair_query2075.xor, columns_query002])
    ⟨16, by decide⟩
  exact pair_query2075.decode

theorem row_a047_c054 : integerRowAt 47 54 = true := by
  exact integerRowAt_of_checked 47 54 (by decide) checked_row2075

theorem coverage_a047_c054 : pairCoverageAt 47 54 = true := by
  exact pairCoverageAt_of_checked 47 54 (by decide) coverage_row2075

theorem checked_row2076 :
    checkIntSupportedRow integerGrams directData pair2076 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2076.xor, columns_query034, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2076_0023
  · exact coefficient_2076_0090
  · exact coefficient_2076_0156
  · exact coefficient_2076_0221
  · exact coefficient_2076_0285
  · exact coefficient_2076_0528
  · exact coefficient_2076_0755
  · exact coefficient_2076_0966
  · exact coefficient_2076_1017
  · exact coefficient_2076_1067
  · exact coefficient_2076_1116
  · exact coefficient_2076_1164
  · exact coefficient_2076_1211
  · exact coefficient_2076_1257
  · exact coefficient_2076_1821
  · exact coefficient_2076_2004
  · exact coefficient_2076_2076
  · exact coefficient_2076_2189
  · exact coefficient_2076_2231
  · exact coefficient_2076_2274

theorem coverage_row2076 :
    checkPairCoverage directData pair2076 = true := by
  apply row_coverage_of_columns directData pair2076 columns034
    (by rw [pair_query2076.xor, columns_query034])
    ⟨16, by decide⟩
  exact pair_query2076.decode

theorem row_a047_c055 : integerRowAt 47 55 = true := by
  exact integerRowAt_of_checked 47 55 (by decide) checked_row2076

theorem coverage_a047_c055 : pairCoverageAt 47 55 = true := by
  exact pairCoverageAt_of_checked 47 55 (by decide) coverage_row2076

theorem checked_row2077 :
    checkIntSupportedRow integerGrams directData pair2077 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2077.xor, columns_query032, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2077_0030
  · exact coefficient_2077_0097
  · exact coefficient_2077_0163
  · exact coefficient_2077_0228
  · exact coefficient_2077_0292
  · exact coefficient_2077_0535
  · exact coefficient_2077_0762
  · exact coefficient_2077_0959
  · exact coefficient_2077_1010
  · exact coefficient_2077_1060
  · exact coefficient_2077_1109
  · exact coefficient_2077_1157
  · exact coefficient_2077_1204
  · exact coefficient_2077_1250
  · exact coefficient_2077_1822
  · exact coefficient_2077_2003
  · exact coefficient_2077_2077
  · exact coefficient_2077_2188
  · exact coefficient_2077_2232
  · exact coefficient_2077_2273

theorem coverage_row2077 :
    checkPairCoverage directData pair2077 = true := by
  apply row_coverage_of_columns directData pair2077 columns032
    (by rw [pair_query2077.xor, columns_query032])
    ⟨16, by decide⟩
  exact pair_query2077.decode

theorem row_a047_c056 : integerRowAt 47 56 = true := by
  exact integerRowAt_of_checked 47 56 (by decide) checked_row2077

theorem coverage_a047_c056 : pairCoverageAt 47 56 = true := by
  exact pairCoverageAt_of_checked 47 56 (by decide) coverage_row2077

theorem checked_row2078 :
    checkIntSupportedRow integerGrams directData pair2078 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2078.xor, columns_query001, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2078_0037
  · exact coefficient_2078_0104
  · exact coefficient_2078_0170
  · exact coefficient_2078_0235
  · exact coefficient_2078_0299
  · exact coefficient_2078_0542
  · exact coefficient_2078_0769
  · exact coefficient_2078_0980
  · exact coefficient_2078_1310
  · exact coefficient_2078_1591
  · exact coefficient_2078_2078
  · exact coefficient_2078_2098
  · exact coefficient_2078_2117
  · exact coefficient_2078_2135
  · exact coefficient_2078_2152
  · exact coefficient_2078_2168
  · exact coefficient_2078_2183
  · exact coefficient_2078_2197
  · exact coefficient_2078_2210
  · exact coefficient_2078_2222

theorem coverage_row2078 :
    checkPairCoverage directData pair2078 = true := by
  apply row_coverage_of_columns directData pair2078 columns001
    (by rw [pair_query2078.xor, columns_query001])
    ⟨10, by decide⟩
  exact pair_query2078.decode

theorem row_a047_c057 : integerRowAt 47 57 = true := by
  exact integerRowAt_of_checked 47 57 (by decide) checked_row2078

theorem coverage_a047_c057 : pairCoverageAt 47 57 = true := by
  exact pairCoverageAt_of_checked 47 57 (by decide) coverage_row2078

theorem checked_row2079 :
    checkIntSupportedRow integerGrams directData pair2079 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2079.xor, columns_query009, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2079_0038
  · exact coefficient_2079_0103
  · exact coefficient_2079_0171
  · exact coefficient_2079_0234
  · exact coefficient_2079_0361
  · exact coefficient_2079_0600
  · exact coefficient_2079_0823
  · exact coefficient_2079_1030
  · exact coefficient_2079_1353
  · exact coefficient_2079_1627
  · exact coefficient_2079_2079
  · exact coefficient_2079_2097
  · exact coefficient_2079_2118
  · exact coefficient_2079_2134

theorem coverage_row2079 :
    checkPairCoverage directData pair2079 = true := by
  apply row_coverage_of_columns directData pair2079 columns009
    (by rw [pair_query2079.xor, columns_query009])
    ⟨10, by decide⟩
  exact pair_query2079.decode

theorem row_a047_c058 : integerRowAt 47 58 = true := by
  exact integerRowAt_of_checked 47 58 (by decide) checked_row2079

theorem coverage_a047_c058 : pairCoverageAt 47 58 = true := by
  exact pairCoverageAt_of_checked 47 58 (by decide) coverage_row2079

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
