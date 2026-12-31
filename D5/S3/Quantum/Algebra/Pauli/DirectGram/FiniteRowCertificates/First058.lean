/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First058
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst058 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First058.rowsFirst058
   digest: Exact rowsFirst058 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First058.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2233 :
    checkIntSupportedRow integerGrams directData pair2233 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2233.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2233_0000
  · exact coefficient_2233_0067
  · exact coefficient_2233_0133
  · exact coefficient_2233_0198
  · exact coefficient_2233_0262
  · exact coefficient_2233_0325
  · exact coefficient_2233_0387
  · exact coefficient_2233_0448
  · exact coefficient_2233_0508
  · exact coefficient_2233_0567
  · exact coefficient_2233_0625
  · exact coefficient_2233_0682
  · exact coefficient_2233_0738
  · exact coefficient_2233_0793
  · exact coefficient_2233_0847
  · exact coefficient_2233_0900
  · exact coefficient_2233_0952
  · exact coefficient_2233_1003
  · exact coefficient_2233_1053
  · exact coefficient_2233_1102
  · exact coefficient_2233_1150
  · exact coefficient_2233_1197
  · exact coefficient_2233_1243
  · exact coefficient_2233_1288
  · exact coefficient_2233_1332
  · exact coefficient_2233_1375
  · exact coefficient_2233_1417
  · exact coefficient_2233_1458
  · exact coefficient_2233_1498
  · exact coefficient_2233_1537
  · exact coefficient_2233_1575
  · exact coefficient_2233_1612
  · exact coefficient_2233_1648
  · exact coefficient_2233_1683
  · exact coefficient_2233_1717
  · exact coefficient_2233_1750
  · exact coefficient_2233_1782
  · exact coefficient_2233_1813
  · exact coefficient_2233_1843
  · exact coefficient_2233_1872
  · exact coefficient_2233_1900
  · exact coefficient_2233_1927
  · exact coefficient_2233_1953
  · exact coefficient_2233_1978
  · exact coefficient_2233_2002
  · exact coefficient_2233_2025
  · exact coefficient_2233_2047
  · exact coefficient_2233_2068
  · exact coefficient_2233_2088
  · exact coefficient_2233_2107
  · exact coefficient_2233_2125
  · exact coefficient_2233_2142
  · exact coefficient_2233_2158
  · exact coefficient_2233_2173
  · exact coefficient_2233_2187
  · exact coefficient_2233_2200
  · exact coefficient_2233_2212
  · exact coefficient_2233_2223
  · exact coefficient_2233_2233
  · exact coefficient_2233_2242
  · exact coefficient_2233_2250
  · exact coefficient_2233_2257
  · exact coefficient_2233_2263
  · exact coefficient_2233_2268
  · exact coefficient_2233_2272
  · exact coefficient_2233_2275
  · exact coefficient_2233_2277

theorem coverage_row2233 :
    checkPairCoverage directData pair2233 = true := by
  apply row_coverage_of_columns directData pair2233 columns000
    (by rw [pair_query2233.xor, columns_query000])
    ⟨58, by decide⟩
  exact pair_query2233.decode

theorem row_a058_c058 : integerRowAt 58 58 = true := by
  exact integerRowAt_of_checked 58 58 (by decide) checked_row2233

theorem coverage_a058_c058 : pairCoverageAt 58 58 = true := by
  exact pairCoverageAt_of_checked 58 58 (by decide) coverage_row2233

theorem checked_row2234 :
    checkIntSupportedRow integerGrams directData pair2234 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2234.xor, columns_query128, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2234_0003
  · exact coefficient_2234_0068
  · exact coefficient_2234_0265
  · exact coefficient_2234_0326
  · exact coefficient_2234_0511
  · exact coefficient_2234_0568
  · exact coefficient_2234_0741
  · exact coefficient_2234_0794
  · exact coefficient_2234_0955
  · exact coefficient_2234_1004
  · exact coefficient_2234_1291
  · exact coefficient_2234_1333
  · exact coefficient_2234_1578
  · exact coefficient_2234_1613
  · exact coefficient_2234_1816
  · exact coefficient_2234_1844
  · exact coefficient_2234_2071
  · exact coefficient_2234_2089
  · exact coefficient_2234_2226
  · exact coefficient_2234_2234

theorem coverage_row2234 :
    checkPairCoverage directData pair2234 = true := by
  apply row_coverage_of_columns directData pair2234 columns128
    (by rw [pair_query2234.xor, columns_query128])
    ⟨19, by decide⟩
  exact pair_query2234.decode

theorem row_a058_c059 : integerRowAt 58 59 = true := by
  exact integerRowAt_of_checked 58 59 (by decide) checked_row2234

theorem coverage_a058_c059 : pairCoverageAt 58 59 = true := by
  exact pairCoverageAt_of_checked 58 59 (by decide) coverage_row2234

theorem checked_row2235 :
    checkIntSupportedRow integerGrams directData pair2235 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2235.xor, columns_query136, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2235_0002
  · exact coefficient_2235_0069
  · exact coefficient_2235_0264
  · exact coefficient_2235_0327
  · exact coefficient_2235_0510
  · exact coefficient_2235_0569
  · exact coefficient_2235_0740
  · exact coefficient_2235_0795
  · exact coefficient_2235_0954
  · exact coefficient_2235_1005
  · exact coefficient_2235_1290
  · exact coefficient_2235_1334
  · exact coefficient_2235_1577
  · exact coefficient_2235_1614
  · exact coefficient_2235_1815
  · exact coefficient_2235_1845
  · exact coefficient_2235_2070
  · exact coefficient_2235_2090
  · exact coefficient_2235_2225
  · exact coefficient_2235_2235

theorem coverage_row2235 :
    checkPairCoverage directData pair2235 = true := by
  apply row_coverage_of_columns directData pair2235 columns136
    (by rw [pair_query2235.xor, columns_query136])
    ⟨19, by decide⟩
  exact pair_query2235.decode

theorem row_a058_c060 : integerRowAt 58 60 = true := by
  exact integerRowAt_of_checked 58 60 (by decide) checked_row2235

theorem coverage_a058_c060 : pairCoverageAt 58 60 = true := by
  exact pairCoverageAt_of_checked 58 60 (by decide) coverage_row2235

theorem checked_row2236 :
    checkIntSupportedRow integerGrams directData pair2236 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2236.xor, columns_query012, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2236_0005
  · exact coefficient_2236_0070
  · exact coefficient_2236_0138
  · exact coefficient_2236_0201
  · exact coefficient_2236_0513
  · exact coefficient_2236_0570
  · exact coefficient_2236_0630
  · exact coefficient_2236_0685
  · exact coefficient_2236_1006
  · exact coefficient_2236_1335
  · exact coefficient_2236_1615
  · exact coefficient_2236_1846
  · exact coefficient_2236_2091
  · exact coefficient_2236_2236

theorem coverage_row2236 :
    checkPairCoverage directData pair2236 = true := by
  apply row_coverage_of_columns directData pair2236 columns012
    (by rw [pair_query2236.xor, columns_query012])
    ⟨13, by decide⟩
  exact pair_query2236.decode

theorem row_a058_c061 : integerRowAt 58 61 = true := by
  exact integerRowAt_of_checked 58 61 (by decide) checked_row2236

theorem coverage_a058_c061 : pairCoverageAt 58 61 = true := by
  exact pairCoverageAt_of_checked 58 61 (by decide) coverage_row2236

theorem checked_row2237 :
    checkIntSupportedRow integerGrams directData pair2237 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2237.xor, columns_query076, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2237_0009
  · exact coefficient_2237_0074
  · exact coefficient_2237_0142
  · exact coefficient_2237_0205
  · exact coefficient_2237_0271
  · exact coefficient_2237_0332
  · exact coefficient_2237_0396
  · exact coefficient_2237_0455
  · exact coefficient_2237_1007
  · exact coefficient_2237_1336
  · exact coefficient_2237_1616
  · exact coefficient_2237_1847
  · exact coefficient_2237_2092
  · exact coefficient_2237_2237

theorem coverage_row2237 :
    checkPairCoverage directData pair2237 = true := by
  apply row_coverage_of_columns directData pair2237 columns076
    (by rw [pair_query2237.xor, columns_query076])
    ⟨13, by decide⟩
  exact pair_query2237.decode

theorem row_a058_c062 : integerRowAt 58 62 = true := by
  exact integerRowAt_of_checked 58 62 (by decide) checked_row2237

theorem coverage_a058_c062 : pairCoverageAt 58 62 = true := by
  exact pairCoverageAt_of_checked 58 62 (by decide) coverage_row2237

theorem checked_row2238 :
    checkIntSupportedRow integerGrams directData pair2238 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2238.xor, columns_query072, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2238_0013
  · exact coefficient_2238_0078
  · exact coefficient_2238_0146
  · exact coefficient_2238_0209
  · exact coefficient_2238_0267
  · exact coefficient_2238_0328
  · exact coefficient_2238_0392
  · exact coefficient_2238_0451
  · exact coefficient_2238_1008
  · exact coefficient_2238_1337
  · exact coefficient_2238_1617
  · exact coefficient_2238_1848
  · exact coefficient_2238_2093
  · exact coefficient_2238_2238

theorem coverage_row2238 :
    checkPairCoverage directData pair2238 = true := by
  apply row_coverage_of_columns directData pair2238 columns072
    (by rw [pair_query2238.xor, columns_query072])
    ⟨13, by decide⟩
  exact pair_query2238.decode

theorem row_a058_c063 : integerRowAt 58 63 = true := by
  exact integerRowAt_of_checked 58 63 (by decide) checked_row2238

theorem coverage_a058_c063 : pairCoverageAt 58 63 = true := by
  exact pairCoverageAt_of_checked 58 63 (by decide) coverage_row2238

theorem checked_row2239 :
    checkIntSupportedRow integerGrams directData pair2239 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2239.xor, columns_query010, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2239_0017
  · exact coefficient_2239_0082
  · exact coefficient_2239_0150
  · exact coefficient_2239_0213
  · exact coefficient_2239_0340
  · exact coefficient_2239_0579
  · exact coefficient_2239_0802
  · exact coefficient_2239_1296
  · exact coefficient_2239_1338
  · exact coefficient_2239_1383
  · exact coefficient_2239_1423
  · exact coefficient_2239_1849
  · exact coefficient_2239_2094
  · exact coefficient_2239_2239

theorem coverage_row2239 :
    checkPairCoverage directData pair2239 = true := by
  apply row_coverage_of_columns directData pair2239 columns010
    (by rw [pair_query2239.xor, columns_query010])
    ⟨13, by decide⟩
  exact pair_query2239.decode

theorem row_a058_c064 : integerRowAt 58 64 = true := by
  exact integerRowAt_of_checked 58 64 (by decide) checked_row2239

theorem coverage_a058_c064 : pairCoverageAt 58 64 = true := by
  exact pairCoverageAt_of_checked 58 64 (by decide) coverage_row2239

theorem checked_row2240 :
    checkIntSupportedRow integerGrams directData pair2240 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2240.xor, columns_query042, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2240_0024
  · exact coefficient_2240_0089
  · exact coefficient_2240_0157
  · exact coefficient_2240_0220
  · exact coefficient_2240_0347
  · exact coefficient_2240_0586
  · exact coefficient_2240_0809
  · exact coefficient_2240_0967
  · exact coefficient_2240_1016
  · exact coefficient_2240_1068
  · exact coefficient_2240_1115
  · exact coefficient_2240_1850
  · exact coefficient_2240_2095
  · exact coefficient_2240_2240

theorem coverage_row2240 :
    checkPairCoverage directData pair2240 = true := by
  apply row_coverage_of_columns directData pair2240 columns042
    (by rw [pair_query2240.xor, columns_query042])
    ⟨13, by decide⟩
  exact pair_query2240.decode

theorem row_a058_c065 : integerRowAt 58 65 = true := by
  exact integerRowAt_of_checked 58 65 (by decide) checked_row2240

theorem coverage_a058_c065 : pairCoverageAt 58 65 = true := by
  exact pairCoverageAt_of_checked 58 65 (by decide) coverage_row2240

theorem checked_row2241 :
    checkIntSupportedRow integerGrams directData pair2241 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2241.xor, columns_query040, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2241_0031
  · exact coefficient_2241_0096
  · exact coefficient_2241_0164
  · exact coefficient_2241_0227
  · exact coefficient_2241_0354
  · exact coefficient_2241_0593
  · exact coefficient_2241_0816
  · exact coefficient_2241_0960
  · exact coefficient_2241_1009
  · exact coefficient_2241_1061
  · exact coefficient_2241_1108
  · exact coefficient_2241_1851
  · exact coefficient_2241_2096
  · exact coefficient_2241_2241

theorem coverage_row2241 :
    checkPairCoverage directData pair2241 = true := by
  apply row_coverage_of_columns directData pair2241 columns040
    (by rw [pair_query2241.xor, columns_query040])
    ⟨13, by decide⟩
  exact pair_query2241.decode

theorem row_a058_c066 : integerRowAt 58 66 = true := by
  exact integerRowAt_of_checked 58 66 (by decide) checked_row2241

theorem coverage_a058_c066 : pairCoverageAt 58 66 = true := by
  exact pairCoverageAt_of_checked 58 66 (by decide) coverage_row2241

theorem rowsAt058 (c : CoeffIndex) : integerRowAt 58 c = true := by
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
  · exact row_a058_c058
  · exact row_a058_c059
  · exact row_a058_c060
  · exact row_a058_c061
  · exact row_a058_c062
  · exact row_a058_c063
  · exact row_a058_c064
  · exact row_a058_c065
  · exact row_a058_c066

theorem rowsFirst058 : allFin 67 (integerRowAt 58) = true :=
  allFin_complete 67 _ rowsAt058

theorem coverageAt058 (c : CoeffIndex) : pairCoverageAt 58 c = true := by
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
  · exact coverage_a058_c058
  · exact coverage_a058_c059
  · exact coverage_a058_c060
  · exact coverage_a058_c061
  · exact coverage_a058_c062
  · exact coverage_a058_c063
  · exact coverage_a058_c064
  · exact coverage_a058_c065
  · exact coverage_a058_c066

theorem coverageFirst058 : allFin 67 (pairCoverageAt 58) = true :=
  allFin_complete 67 _ coverageAt058

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
