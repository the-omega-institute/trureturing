/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First062
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst062 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First062.rowsFirst062
   digest: Exact rowsFirst062 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First062.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2263 :
    checkIntSupportedRow integerGrams directData pair2263 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2263.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2263_0000
  · exact coefficient_2263_0067
  · exact coefficient_2263_0133
  · exact coefficient_2263_0198
  · exact coefficient_2263_0262
  · exact coefficient_2263_0325
  · exact coefficient_2263_0387
  · exact coefficient_2263_0448
  · exact coefficient_2263_0508
  · exact coefficient_2263_0567
  · exact coefficient_2263_0625
  · exact coefficient_2263_0682
  · exact coefficient_2263_0738
  · exact coefficient_2263_0793
  · exact coefficient_2263_0847
  · exact coefficient_2263_0900
  · exact coefficient_2263_0952
  · exact coefficient_2263_1003
  · exact coefficient_2263_1053
  · exact coefficient_2263_1102
  · exact coefficient_2263_1150
  · exact coefficient_2263_1197
  · exact coefficient_2263_1243
  · exact coefficient_2263_1288
  · exact coefficient_2263_1332
  · exact coefficient_2263_1375
  · exact coefficient_2263_1417
  · exact coefficient_2263_1458
  · exact coefficient_2263_1498
  · exact coefficient_2263_1537
  · exact coefficient_2263_1575
  · exact coefficient_2263_1612
  · exact coefficient_2263_1648
  · exact coefficient_2263_1683
  · exact coefficient_2263_1717
  · exact coefficient_2263_1750
  · exact coefficient_2263_1782
  · exact coefficient_2263_1813
  · exact coefficient_2263_1843
  · exact coefficient_2263_1872
  · exact coefficient_2263_1900
  · exact coefficient_2263_1927
  · exact coefficient_2263_1953
  · exact coefficient_2263_1978
  · exact coefficient_2263_2002
  · exact coefficient_2263_2025
  · exact coefficient_2263_2047
  · exact coefficient_2263_2068
  · exact coefficient_2263_2088
  · exact coefficient_2263_2107
  · exact coefficient_2263_2125
  · exact coefficient_2263_2142
  · exact coefficient_2263_2158
  · exact coefficient_2263_2173
  · exact coefficient_2263_2187
  · exact coefficient_2263_2200
  · exact coefficient_2263_2212
  · exact coefficient_2263_2223
  · exact coefficient_2263_2233
  · exact coefficient_2263_2242
  · exact coefficient_2263_2250
  · exact coefficient_2263_2257
  · exact coefficient_2263_2263
  · exact coefficient_2263_2268
  · exact coefficient_2263_2272
  · exact coefficient_2263_2275
  · exact coefficient_2263_2277

theorem coverage_row2263 :
    checkPairCoverage directData pair2263 = true := by
  apply row_coverage_of_columns directData pair2263 columns000
    (by rw [pair_query2263.xor, columns_query000])
    ⟨62, by decide⟩
  exact pair_query2263.decode

theorem row_a062_c062 : integerRowAt 62 62 = true := by
  exact integerRowAt_of_checked 62 62 (by decide) checked_row2263

theorem coverage_a062_c062 : pairCoverageAt 62 62 = true := by
  exact pairCoverageAt_of_checked 62 62 (by decide) coverage_row2263

theorem checked_row2264 :
    checkIntSupportedRow integerGrams directData pair2264 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2264.xor, columns_query004, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2264_0004
  · exact coefficient_2264_0071
  · exact coefficient_2264_0137
  · exact coefficient_2264_0202
  · exact coefficient_2264_0512
  · exact coefficient_2264_0571
  · exact coefficient_2264_0629
  · exact coefficient_2264_0686
  · exact coefficient_2264_0956
  · exact coefficient_2264_1198
  · exact coefficient_2264_1292
  · exact coefficient_2264_1499
  · exact coefficient_2264_1579
  · exact coefficient_2264_1751
  · exact coefficient_2264_1817
  · exact coefficient_2264_1954
  · exact coefficient_2264_2072
  · exact coefficient_2264_2159
  · exact coefficient_2264_2227
  · exact coefficient_2264_2264

theorem coverage_row2264 :
    checkPairCoverage directData pair2264 = true := by
  apply row_coverage_of_columns directData pair2264 columns004
    (by rw [pair_query2264.xor, columns_query004])
    ⟨19, by decide⟩
  exact pair_query2264.decode

theorem row_a062_c063 : integerRowAt 62 63 = true := by
  exact integerRowAt_of_checked 62 63 (by decide) checked_row2264

theorem coverage_a062_c063 : pairCoverageAt 62 63 = true := by
  exact pairCoverageAt_of_checked 62 63 (by decide) coverage_row2264

theorem checked_row2265 :
    checkIntSupportedRow integerGrams directData pair2265 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2265.xor, columns_query070, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2265_0021
  · exact coefficient_2265_0280
  · exact coefficient_2265_0516
  · exact coefficient_2265_0575
  · exact coefficient_2265_0633
  · exact coefficient_2265_0690
  · exact coefficient_2265_0746
  · exact coefficient_2265_1300
  · exact coefficient_2265_1467
  · exact coefficient_2265_1500
  · exact coefficient_2265_1542
  · exact coefficient_2265_1955
  · exact coefficient_2265_2160
  · exact coefficient_2265_2265

theorem coverage_row2265 :
    checkPairCoverage directData pair2265 = true := by
  apply row_coverage_of_columns directData pair2265 columns070
    (by rw [pair_query2265.xor, columns_query070])
    ⟨13, by decide⟩
  exact pair_query2265.decode

theorem row_a062_c064 : integerRowAt 62 64 = true := by
  exact integerRowAt_of_checked 62 64 (by decide) checked_row2265

theorem coverage_a062_c064 : pairCoverageAt 62 64 = true := by
  exact pairCoverageAt_of_checked 62 64 (by decide) coverage_row2265

theorem checked_row2266 :
    checkIntSupportedRow integerGrams directData pair2266 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2266.xor, columns_query102, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2266_0028
  · exact coefficient_2266_0287
  · exact coefficient_2266_0523
  · exact coefficient_2266_0582
  · exact coefficient_2266_0640
  · exact coefficient_2266_0697
  · exact coefficient_2266_0753
  · exact coefficient_2266_0971
  · exact coefficient_2266_1166
  · exact coefficient_2266_1206
  · exact coefficient_2266_1255
  · exact coefficient_2266_1956
  · exact coefficient_2266_2161
  · exact coefficient_2266_2266

theorem coverage_row2266 :
    checkPairCoverage directData pair2266 = true := by
  apply row_coverage_of_columns directData pair2266 columns102
    (by rw [pair_query2266.xor, columns_query102])
    ⟨13, by decide⟩
  exact pair_query2266.decode

theorem row_a062_c065 : integerRowAt 62 65 = true := by
  exact integerRowAt_of_checked 62 65 (by decide) checked_row2266

theorem coverage_a062_c065 : pairCoverageAt 62 65 = true := by
  exact pairCoverageAt_of_checked 62 65 (by decide) coverage_row2266

theorem checked_row2267 :
    checkIntSupportedRow integerGrams directData pair2267 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2267.xor, columns_query100, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2267_0035
  · exact coefficient_2267_0294
  · exact coefficient_2267_0530
  · exact coefficient_2267_0589
  · exact coefficient_2267_0647
  · exact coefficient_2267_0704
  · exact coefficient_2267_0760
  · exact coefficient_2267_0964
  · exact coefficient_2267_1159
  · exact coefficient_2267_1199
  · exact coefficient_2267_1248
  · exact coefficient_2267_1957
  · exact coefficient_2267_2162
  · exact coefficient_2267_2267

theorem coverage_row2267 :
    checkPairCoverage directData pair2267 = true := by
  apply row_coverage_of_columns directData pair2267 columns100
    (by rw [pair_query2267.xor, columns_query100])
    ⟨13, by decide⟩
  exact pair_query2267.decode

theorem row_a062_c066 : integerRowAt 62 66 = true := by
  exact integerRowAt_of_checked 62 66 (by decide) checked_row2267

theorem coverage_a062_c066 : pairCoverageAt 62 66 = true := by
  exact pairCoverageAt_of_checked 62 66 (by decide) coverage_row2267

theorem rowsAt062 (c : CoeffIndex) : integerRowAt 62 c = true := by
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
  · rfl
  · rfl
  · exact row_a062_c062
  · exact row_a062_c063
  · exact row_a062_c064
  · exact row_a062_c065
  · exact row_a062_c066

theorem rowsFirst062 : allFin 67 (integerRowAt 62) = true :=
  allFin_complete 67 _ rowsAt062

theorem coverageAt062 (c : CoeffIndex) : pairCoverageAt 62 c = true := by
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
  · rfl
  · rfl
  · exact coverage_a062_c062
  · exact coverage_a062_c063
  · exact coverage_a062_c064
  · exact coverage_a062_c065
  · exact coverage_a062_c066

theorem coverageFirst062 : allFin 67 (pairCoverageAt 62) = true :=
  allFin_complete 67 _ coverageAt062

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
