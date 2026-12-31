/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First060
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst060 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First060.rowsFirst060
   digest: Exact rowsFirst060 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First060.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2250 :
    checkIntSupportedRow integerGrams directData pair2250 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2250.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2250_0000
  · exact coefficient_2250_0067
  · exact coefficient_2250_0133
  · exact coefficient_2250_0198
  · exact coefficient_2250_0262
  · exact coefficient_2250_0325
  · exact coefficient_2250_0387
  · exact coefficient_2250_0448
  · exact coefficient_2250_0508
  · exact coefficient_2250_0567
  · exact coefficient_2250_0625
  · exact coefficient_2250_0682
  · exact coefficient_2250_0738
  · exact coefficient_2250_0793
  · exact coefficient_2250_0847
  · exact coefficient_2250_0900
  · exact coefficient_2250_0952
  · exact coefficient_2250_1003
  · exact coefficient_2250_1053
  · exact coefficient_2250_1102
  · exact coefficient_2250_1150
  · exact coefficient_2250_1197
  · exact coefficient_2250_1243
  · exact coefficient_2250_1288
  · exact coefficient_2250_1332
  · exact coefficient_2250_1375
  · exact coefficient_2250_1417
  · exact coefficient_2250_1458
  · exact coefficient_2250_1498
  · exact coefficient_2250_1537
  · exact coefficient_2250_1575
  · exact coefficient_2250_1612
  · exact coefficient_2250_1648
  · exact coefficient_2250_1683
  · exact coefficient_2250_1717
  · exact coefficient_2250_1750
  · exact coefficient_2250_1782
  · exact coefficient_2250_1813
  · exact coefficient_2250_1843
  · exact coefficient_2250_1872
  · exact coefficient_2250_1900
  · exact coefficient_2250_1927
  · exact coefficient_2250_1953
  · exact coefficient_2250_1978
  · exact coefficient_2250_2002
  · exact coefficient_2250_2025
  · exact coefficient_2250_2047
  · exact coefficient_2250_2068
  · exact coefficient_2250_2088
  · exact coefficient_2250_2107
  · exact coefficient_2250_2125
  · exact coefficient_2250_2142
  · exact coefficient_2250_2158
  · exact coefficient_2250_2173
  · exact coefficient_2250_2187
  · exact coefficient_2250_2200
  · exact coefficient_2250_2212
  · exact coefficient_2250_2223
  · exact coefficient_2250_2233
  · exact coefficient_2250_2242
  · exact coefficient_2250_2250
  · exact coefficient_2250_2257
  · exact coefficient_2250_2263
  · exact coefficient_2250_2268
  · exact coefficient_2250_2272
  · exact coefficient_2250_2275
  · exact coefficient_2250_2277

theorem coverage_row2250 :
    checkPairCoverage directData pair2250 = true := by
  apply row_coverage_of_columns directData pair2250 columns000
    (by rw [pair_query2250.xor, columns_query000])
    ⟨60, by decide⟩
  exact pair_query2250.decode

theorem row_a060_c060 : integerRowAt 60 60 = true := by
  exact integerRowAt_of_checked 60 60 (by decide) checked_row2250

theorem coverage_a060_c060 : pairCoverageAt 60 60 = true := by
  exact pairCoverageAt_of_checked 60 60 (by decide) coverage_row2250

theorem checked_row2251 :
    checkIntSupportedRow integerGrams directData pair2251 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2251.xor, columns_query132, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2251_0007
  · exact coefficient_2251_0072
  · exact coefficient_2251_0136
  · exact coefficient_2251_0199
  · exact coefficient_2251_0515
  · exact coefficient_2251_0572
  · exact coefficient_2251_0628
  · exact coefficient_2251_0683
  · exact coefficient_2251_1103
  · exact coefficient_2251_1418
  · exact coefficient_2251_1684
  · exact coefficient_2251_1901
  · exact coefficient_2251_2126
  · exact coefficient_2251_2251

theorem coverage_row2251 :
    checkPairCoverage directData pair2251 = true := by
  apply row_coverage_of_columns directData pair2251 columns132
    (by rw [pair_query2251.xor, columns_query132])
    ⟨13, by decide⟩
  exact pair_query2251.decode

theorem row_a060_c061 : integerRowAt 60 61 = true := by
  exact integerRowAt_of_checked 60 61 (by decide) checked_row2251

theorem coverage_a060_c061 : pairCoverageAt 60 61 = true := by
  exact pairCoverageAt_of_checked 60 61 (by decide) coverage_row2251

theorem checked_row2252 :
    checkIntSupportedRow integerGrams directData pair2252 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2252.xor, columns_query196, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2252_0011
  · exact coefficient_2252_0076
  · exact coefficient_2252_0140
  · exact coefficient_2252_0203
  · exact coefficient_2252_0273
  · exact coefficient_2252_0334
  · exact coefficient_2252_0394
  · exact coefficient_2252_0453
  · exact coefficient_2252_1104
  · exact coefficient_2252_1419
  · exact coefficient_2252_1685
  · exact coefficient_2252_1902
  · exact coefficient_2252_2127
  · exact coefficient_2252_2252

theorem coverage_row2252 :
    checkPairCoverage directData pair2252 = true := by
  apply row_coverage_of_columns directData pair2252 columns196
    (by rw [pair_query2252.xor, columns_query196])
    ⟨13, by decide⟩
  exact pair_query2252.decode

theorem row_a060_c062 : integerRowAt 60 62 = true := by
  exact integerRowAt_of_checked 60 62 (by decide) checked_row2252

theorem coverage_a060_c062 : pairCoverageAt 60 62 = true := by
  exact pairCoverageAt_of_checked 60 62 (by decide) coverage_row2252

theorem checked_row2253 :
    checkIntSupportedRow integerGrams directData pair2253 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2253.xor, columns_query192, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2253_0015
  · exact coefficient_2253_0080
  · exact coefficient_2253_0144
  · exact coefficient_2253_0207
  · exact coefficient_2253_0269
  · exact coefficient_2253_0330
  · exact coefficient_2253_0390
  · exact coefficient_2253_0449
  · exact coefficient_2253_1105
  · exact coefficient_2253_1420
  · exact coefficient_2253_1686
  · exact coefficient_2253_1903
  · exact coefficient_2253_2128
  · exact coefficient_2253_2253

theorem coverage_row2253 :
    checkPairCoverage directData pair2253 = true := by
  apply row_coverage_of_columns directData pair2253 columns192
    (by rw [pair_query2253.xor, columns_query192])
    ⟨13, by decide⟩
  exact pair_query2253.decode

theorem row_a060_c063 : integerRowAt 60 63 = true := by
  exact integerRowAt_of_checked 60 63 (by decide) checked_row2253

theorem coverage_a060_c063 : pairCoverageAt 60 63 = true := by
  exact pairCoverageAt_of_checked 60 63 (by decide) coverage_row2253

theorem checked_row2254 :
    checkIntSupportedRow integerGrams directData pair2254 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2254.xor, columns_query130, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2254_0019
  · exact coefficient_2254_0084
  · exact coefficient_2254_0148
  · exact coefficient_2254_0211
  · exact coefficient_2254_0461
  · exact coefficient_2254_0692
  · exact coefficient_2254_0907
  · exact coefficient_2254_1298
  · exact coefficient_2254_1340
  · exact coefficient_2254_1381
  · exact coefficient_2254_1421
  · exact coefficient_2254_1904
  · exact coefficient_2254_2129
  · exact coefficient_2254_2254

theorem coverage_row2254 :
    checkPairCoverage directData pair2254 = true := by
  apply row_coverage_of_columns directData pair2254 columns130
    (by rw [pair_query2254.xor, columns_query130])
    ⟨13, by decide⟩
  exact pair_query2254.decode

theorem row_a060_c064 : integerRowAt 60 64 = true := by
  exact integerRowAt_of_checked 60 64 (by decide) checked_row2254

theorem coverage_a060_c064 : pairCoverageAt 60 64 = true := by
  exact pairCoverageAt_of_checked 60 64 (by decide) coverage_row2254

theorem checked_row2255 :
    checkIntSupportedRow integerGrams directData pair2255 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2255.xor, columns_query162, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2255_0026
  · exact coefficient_2255_0091
  · exact coefficient_2255_0155
  · exact coefficient_2255_0218
  · exact coefficient_2255_0468
  · exact coefficient_2255_0699
  · exact coefficient_2255_0914
  · exact coefficient_2255_0969
  · exact coefficient_2255_1018
  · exact coefficient_2255_1066
  · exact coefficient_2255_1113
  · exact coefficient_2255_1905
  · exact coefficient_2255_2130
  · exact coefficient_2255_2255

theorem coverage_row2255 :
    checkPairCoverage directData pair2255 = true := by
  apply row_coverage_of_columns directData pair2255 columns162
    (by rw [pair_query2255.xor, columns_query162])
    ⟨13, by decide⟩
  exact pair_query2255.decode

theorem row_a060_c065 : integerRowAt 60 65 = true := by
  exact integerRowAt_of_checked 60 65 (by decide) checked_row2255

theorem coverage_a060_c065 : pairCoverageAt 60 65 = true := by
  exact pairCoverageAt_of_checked 60 65 (by decide) coverage_row2255

theorem checked_row2256 :
    checkIntSupportedRow integerGrams directData pair2256 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2256.xor, columns_query160, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2256_0033
  · exact coefficient_2256_0098
  · exact coefficient_2256_0162
  · exact coefficient_2256_0225
  · exact coefficient_2256_0475
  · exact coefficient_2256_0706
  · exact coefficient_2256_0921
  · exact coefficient_2256_0962
  · exact coefficient_2256_1011
  · exact coefficient_2256_1059
  · exact coefficient_2256_1106
  · exact coefficient_2256_1906
  · exact coefficient_2256_2131
  · exact coefficient_2256_2256

theorem coverage_row2256 :
    checkPairCoverage directData pair2256 = true := by
  apply row_coverage_of_columns directData pair2256 columns160
    (by rw [pair_query2256.xor, columns_query160])
    ⟨13, by decide⟩
  exact pair_query2256.decode

theorem row_a060_c066 : integerRowAt 60 66 = true := by
  exact integerRowAt_of_checked 60 66 (by decide) checked_row2256

theorem coverage_a060_c066 : pairCoverageAt 60 66 = true := by
  exact pairCoverageAt_of_checked 60 66 (by decide) coverage_row2256

theorem rowsAt060 (c : CoeffIndex) : integerRowAt 60 c = true := by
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
  · rfl
  · exact row_a060_c060
  · exact row_a060_c061
  · exact row_a060_c062
  · exact row_a060_c063
  · exact row_a060_c064
  · exact row_a060_c065
  · exact row_a060_c066

theorem rowsFirst060 : allFin 67 (integerRowAt 60) = true :=
  allFin_complete 67 _ rowsAt060

theorem coverageAt060 (c : CoeffIndex) : pairCoverageAt 60 c = true := by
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
  · rfl
  · exact coverage_a060_c060
  · exact coverage_a060_c061
  · exact coverage_a060_c062
  · exact coverage_a060_c063
  · exact coverage_a060_c064
  · exact coverage_a060_c065
  · exact coverage_a060_c066

theorem coverageFirst060 : allFin 67 (pairCoverageAt 60) = true :=
  allFin_complete 67 _ coverageAt060

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
