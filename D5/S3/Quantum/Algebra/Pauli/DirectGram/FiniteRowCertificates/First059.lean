/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst059 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059.rowsFirst059
   digest: Exact rowsFirst059 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First059.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2242 :
    checkIntSupportedRow integerGrams directData pair2242 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2242.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2242_0000
  · exact coefficient_2242_0067
  · exact coefficient_2242_0133
  · exact coefficient_2242_0198
  · exact coefficient_2242_0262
  · exact coefficient_2242_0325
  · exact coefficient_2242_0387
  · exact coefficient_2242_0448
  · exact coefficient_2242_0508
  · exact coefficient_2242_0567
  · exact coefficient_2242_0625
  · exact coefficient_2242_0682
  · exact coefficient_2242_0738
  · exact coefficient_2242_0793
  · exact coefficient_2242_0847
  · exact coefficient_2242_0900
  · exact coefficient_2242_0952
  · exact coefficient_2242_1003
  · exact coefficient_2242_1053
  · exact coefficient_2242_1102
  · exact coefficient_2242_1150
  · exact coefficient_2242_1197
  · exact coefficient_2242_1243
  · exact coefficient_2242_1288
  · exact coefficient_2242_1332
  · exact coefficient_2242_1375
  · exact coefficient_2242_1417
  · exact coefficient_2242_1458
  · exact coefficient_2242_1498
  · exact coefficient_2242_1537
  · exact coefficient_2242_1575
  · exact coefficient_2242_1612
  · exact coefficient_2242_1648
  · exact coefficient_2242_1683
  · exact coefficient_2242_1717
  · exact coefficient_2242_1750
  · exact coefficient_2242_1782
  · exact coefficient_2242_1813
  · exact coefficient_2242_1843
  · exact coefficient_2242_1872
  · exact coefficient_2242_1900
  · exact coefficient_2242_1927
  · exact coefficient_2242_1953
  · exact coefficient_2242_1978
  · exact coefficient_2242_2002
  · exact coefficient_2242_2025
  · exact coefficient_2242_2047
  · exact coefficient_2242_2068
  · exact coefficient_2242_2088
  · exact coefficient_2242_2107
  · exact coefficient_2242_2125
  · exact coefficient_2242_2142
  · exact coefficient_2242_2158
  · exact coefficient_2242_2173
  · exact coefficient_2242_2187
  · exact coefficient_2242_2200
  · exact coefficient_2242_2212
  · exact coefficient_2242_2223
  · exact coefficient_2242_2233
  · exact coefficient_2242_2242
  · exact coefficient_2242_2250
  · exact coefficient_2242_2257
  · exact coefficient_2242_2263
  · exact coefficient_2242_2268
  · exact coefficient_2242_2272
  · exact coefficient_2242_2275
  · exact coefficient_2242_2277

theorem coverage_row2242 :
    checkPairCoverage directData pair2242 = true := by
  apply row_coverage_of_columns directData pair2242 columns000
    (by rw [pair_query2242.xor, columns_query000])
    ⟨59, by decide⟩
  exact pair_query2242.decode

theorem row_a059_c059 : integerRowAt 59 59 = true := by
  exact integerRowAt_of_checked 59 59 (by decide) checked_row2242

theorem coverage_a059_c059 : pairCoverageAt 59 59 = true := by
  exact pairCoverageAt_of_checked 59 59 (by decide) coverage_row2242

theorem checked_row2243 :
    checkIntSupportedRow integerGrams directData pair2243 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2243.xor, columns_query008, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2243_0001
  · exact coefficient_2243_0134
  · exact coefficient_2243_0263
  · exact coefficient_2243_0388
  · exact coefficient_2243_0509
  · exact coefficient_2243_0626
  · exact coefficient_2243_0739
  · exact coefficient_2243_0848
  · exact coefficient_2243_0953
  · exact coefficient_2243_1054
  · exact coefficient_2243_1289
  · exact coefficient_2243_1376
  · exact coefficient_2243_1576
  · exact coefficient_2243_1649
  · exact coefficient_2243_1814
  · exact coefficient_2243_1873
  · exact coefficient_2243_2069
  · exact coefficient_2243_2108
  · exact coefficient_2243_2224
  · exact coefficient_2243_2243

theorem coverage_row2243 :
    checkPairCoverage directData pair2243 = true := by
  apply row_coverage_of_columns directData pair2243 columns008
    (by rw [pair_query2243.xor, columns_query008])
    ⟨19, by decide⟩
  exact pair_query2243.decode

theorem row_a059_c060 : integerRowAt 59 60 = true := by
  exact integerRowAt_of_checked 59 60 (by decide) checked_row2243

theorem coverage_a059_c060 : pairCoverageAt 59 60 = true := by
  exact pairCoverageAt_of_checked 59 60 (by decide) coverage_row2243

theorem checked_row2244 :
    checkIntSupportedRow integerGrams directData pair2244 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2244.xor, columns_query140, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2244_0006
  · exact coefficient_2244_0073
  · exact coefficient_2244_0135
  · exact coefficient_2244_0200
  · exact coefficient_2244_0514
  · exact coefficient_2244_0573
  · exact coefficient_2244_0627
  · exact coefficient_2244_0684
  · exact coefficient_2244_1055
  · exact coefficient_2244_1377
  · exact coefficient_2244_1650
  · exact coefficient_2244_1874
  · exact coefficient_2244_2109
  · exact coefficient_2244_2244

theorem coverage_row2244 :
    checkPairCoverage directData pair2244 = true := by
  apply row_coverage_of_columns directData pair2244 columns140
    (by rw [pair_query2244.xor, columns_query140])
    ⟨13, by decide⟩
  exact pair_query2244.decode

theorem row_a059_c061 : integerRowAt 59 61 = true := by
  exact integerRowAt_of_checked 59 61 (by decide) checked_row2244

theorem coverage_a059_c061 : pairCoverageAt 59 61 = true := by
  exact pairCoverageAt_of_checked 59 61 (by decide) coverage_row2244

theorem checked_row2245 :
    checkIntSupportedRow integerGrams directData pair2245 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2245.xor, columns_query204, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2245_0010
  · exact coefficient_2245_0077
  · exact coefficient_2245_0139
  · exact coefficient_2245_0204
  · exact coefficient_2245_0272
  · exact coefficient_2245_0335
  · exact coefficient_2245_0393
  · exact coefficient_2245_0454
  · exact coefficient_2245_1056
  · exact coefficient_2245_1378
  · exact coefficient_2245_1651
  · exact coefficient_2245_1875
  · exact coefficient_2245_2110
  · exact coefficient_2245_2245

theorem coverage_row2245 :
    checkPairCoverage directData pair2245 = true := by
  apply row_coverage_of_columns directData pair2245 columns204
    (by rw [pair_query2245.xor, columns_query204])
    ⟨13, by decide⟩
  exact pair_query2245.decode

theorem row_a059_c062 : integerRowAt 59 62 = true := by
  exact integerRowAt_of_checked 59 62 (by decide) checked_row2245

theorem coverage_a059_c062 : pairCoverageAt 59 62 = true := by
  exact pairCoverageAt_of_checked 59 62 (by decide) coverage_row2245

theorem checked_row2246 :
    checkIntSupportedRow integerGrams directData pair2246 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2246.xor, columns_query200, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2246_0014
  · exact coefficient_2246_0081
  · exact coefficient_2246_0143
  · exact coefficient_2246_0208
  · exact coefficient_2246_0268
  · exact coefficient_2246_0331
  · exact coefficient_2246_0389
  · exact coefficient_2246_0450
  · exact coefficient_2246_1057
  · exact coefficient_2246_1379
  · exact coefficient_2246_1652
  · exact coefficient_2246_1876
  · exact coefficient_2246_2111
  · exact coefficient_2246_2246

theorem coverage_row2246 :
    checkPairCoverage directData pair2246 = true := by
  apply row_coverage_of_columns directData pair2246 columns200
    (by rw [pair_query2246.xor, columns_query200])
    ⟨13, by decide⟩
  exact pair_query2246.decode

theorem row_a059_c063 : integerRowAt 59 63 = true := by
  exact integerRowAt_of_checked 59 63 (by decide) checked_row2246

theorem coverage_a059_c063 : pairCoverageAt 59 63 = true := by
  exact pairCoverageAt_of_checked 59 63 (by decide) coverage_row2246

theorem checked_row2247 :
    checkIntSupportedRow integerGrams directData pair2247 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2247.xor, columns_query138, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2247_0018
  · exact coefficient_2247_0085
  · exact coefficient_2247_0147
  · exact coefficient_2247_0212
  · exact coefficient_2247_0401
  · exact coefficient_2247_0636
  · exact coefficient_2247_0855
  · exact coefficient_2247_1297
  · exact coefficient_2247_1341
  · exact coefficient_2247_1380
  · exact coefficient_2247_1422
  · exact coefficient_2247_1877
  · exact coefficient_2247_2112
  · exact coefficient_2247_2247

theorem coverage_row2247 :
    checkPairCoverage directData pair2247 = true := by
  apply row_coverage_of_columns directData pair2247 columns138
    (by rw [pair_query2247.xor, columns_query138])
    ⟨13, by decide⟩
  exact pair_query2247.decode

theorem row_a059_c064 : integerRowAt 59 64 = true := by
  exact integerRowAt_of_checked 59 64 (by decide) checked_row2247

theorem coverage_a059_c064 : pairCoverageAt 59 64 = true := by
  exact pairCoverageAt_of_checked 59 64 (by decide) coverage_row2247

theorem checked_row2248 :
    checkIntSupportedRow integerGrams directData pair2248 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2248.xor, columns_query170, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2248_0025
  · exact coefficient_2248_0092
  · exact coefficient_2248_0154
  · exact coefficient_2248_0219
  · exact coefficient_2248_0408
  · exact coefficient_2248_0643
  · exact coefficient_2248_0862
  · exact coefficient_2248_0968
  · exact coefficient_2248_1019
  · exact coefficient_2248_1065
  · exact coefficient_2248_1114
  · exact coefficient_2248_1878
  · exact coefficient_2248_2113
  · exact coefficient_2248_2248

theorem coverage_row2248 :
    checkPairCoverage directData pair2248 = true := by
  apply row_coverage_of_columns directData pair2248 columns170
    (by rw [pair_query2248.xor, columns_query170])
    ⟨13, by decide⟩
  exact pair_query2248.decode

theorem row_a059_c065 : integerRowAt 59 65 = true := by
  exact integerRowAt_of_checked 59 65 (by decide) checked_row2248

theorem coverage_a059_c065 : pairCoverageAt 59 65 = true := by
  exact pairCoverageAt_of_checked 59 65 (by decide) coverage_row2248

theorem checked_row2249 :
    checkIntSupportedRow integerGrams directData pair2249 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2249.xor, columns_query168, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2249_0032
  · exact coefficient_2249_0099
  · exact coefficient_2249_0161
  · exact coefficient_2249_0226
  · exact coefficient_2249_0415
  · exact coefficient_2249_0650
  · exact coefficient_2249_0869
  · exact coefficient_2249_0961
  · exact coefficient_2249_1012
  · exact coefficient_2249_1058
  · exact coefficient_2249_1107
  · exact coefficient_2249_1879
  · exact coefficient_2249_2114
  · exact coefficient_2249_2249

theorem coverage_row2249 :
    checkPairCoverage directData pair2249 = true := by
  apply row_coverage_of_columns directData pair2249 columns168
    (by rw [pair_query2249.xor, columns_query168])
    ⟨13, by decide⟩
  exact pair_query2249.decode

theorem row_a059_c066 : integerRowAt 59 66 = true := by
  exact integerRowAt_of_checked 59 66 (by decide) checked_row2249

theorem coverage_a059_c066 : pairCoverageAt 59 66 = true := by
  exact pairCoverageAt_of_checked 59 66 (by decide) coverage_row2249

theorem rowsAt059 (c : CoeffIndex) : integerRowAt 59 c = true := by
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
  · rfl
  · rfl
  · rfl
  · exact row_a059_c059
  · exact row_a059_c060
  · exact row_a059_c061
  · exact row_a059_c062
  · exact row_a059_c063
  · exact row_a059_c064
  · exact row_a059_c065
  · exact row_a059_c066

theorem rowsFirst059 : allFin 67 (integerRowAt 59) = true :=
  allFin_complete 67 _ rowsAt059

theorem coverageAt059 (c : CoeffIndex) : pairCoverageAt 59 c = true := by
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
  · rfl
  · rfl
  · rfl
  · exact coverage_a059_c059
  · exact coverage_a059_c060
  · exact coverage_a059_c061
  · exact coverage_a059_c062
  · exact coverage_a059_c063
  · exact coverage_a059_c064
  · exact coverage_a059_c065
  · exact coverage_a059_c066

theorem coverageFirst059 : allFin 67 (pairCoverageAt 59) = true :=
  allFin_complete 67 _ coverageAt059

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
