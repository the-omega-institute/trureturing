/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First063
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst063 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First063.rowsFirst063
   digest: Exact rowsFirst063 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First063.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2268 :
    checkIntSupportedRow integerGrams directData pair2268 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2268.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2268_0000
  · exact coefficient_2268_0067
  · exact coefficient_2268_0133
  · exact coefficient_2268_0198
  · exact coefficient_2268_0262
  · exact coefficient_2268_0325
  · exact coefficient_2268_0387
  · exact coefficient_2268_0448
  · exact coefficient_2268_0508
  · exact coefficient_2268_0567
  · exact coefficient_2268_0625
  · exact coefficient_2268_0682
  · exact coefficient_2268_0738
  · exact coefficient_2268_0793
  · exact coefficient_2268_0847
  · exact coefficient_2268_0900
  · exact coefficient_2268_0952
  · exact coefficient_2268_1003
  · exact coefficient_2268_1053
  · exact coefficient_2268_1102
  · exact coefficient_2268_1150
  · exact coefficient_2268_1197
  · exact coefficient_2268_1243
  · exact coefficient_2268_1288
  · exact coefficient_2268_1332
  · exact coefficient_2268_1375
  · exact coefficient_2268_1417
  · exact coefficient_2268_1458
  · exact coefficient_2268_1498
  · exact coefficient_2268_1537
  · exact coefficient_2268_1575
  · exact coefficient_2268_1612
  · exact coefficient_2268_1648
  · exact coefficient_2268_1683
  · exact coefficient_2268_1717
  · exact coefficient_2268_1750
  · exact coefficient_2268_1782
  · exact coefficient_2268_1813
  · exact coefficient_2268_1843
  · exact coefficient_2268_1872
  · exact coefficient_2268_1900
  · exact coefficient_2268_1927
  · exact coefficient_2268_1953
  · exact coefficient_2268_1978
  · exact coefficient_2268_2002
  · exact coefficient_2268_2025
  · exact coefficient_2268_2047
  · exact coefficient_2268_2068
  · exact coefficient_2268_2088
  · exact coefficient_2268_2107
  · exact coefficient_2268_2125
  · exact coefficient_2268_2142
  · exact coefficient_2268_2158
  · exact coefficient_2268_2173
  · exact coefficient_2268_2187
  · exact coefficient_2268_2200
  · exact coefficient_2268_2212
  · exact coefficient_2268_2223
  · exact coefficient_2268_2233
  · exact coefficient_2268_2242
  · exact coefficient_2268_2250
  · exact coefficient_2268_2257
  · exact coefficient_2268_2263
  · exact coefficient_2268_2268
  · exact coefficient_2268_2272
  · exact coefficient_2268_2275
  · exact coefficient_2268_2277

theorem coverage_row2268 :
    checkPairCoverage directData pair2268 = true := by
  apply row_coverage_of_columns directData pair2268 columns000
    (by rw [pair_query2268.xor, columns_query000])
    ⟨63, by decide⟩
  exact pair_query2268.decode

theorem row_a063_c063 : integerRowAt 63 63 = true := by
  exact integerRowAt_of_checked 63 63 (by decide) checked_row2268

theorem coverage_a063_c063 : pairCoverageAt 63 63 = true := by
  exact pairCoverageAt_of_checked 63 63 (by decide) coverage_row2268

theorem checked_row2269 :
    checkIntSupportedRow integerGrams directData pair2269 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2269.xor, columns_query066, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2269_0022
  · exact coefficient_2269_0279
  · exact coefficient_2269_0520
  · exact coefficient_2269_0742
  · exact coefficient_2269_0797
  · exact coefficient_2269_0851
  · exact coefficient_2269_0904
  · exact coefficient_2269_1301
  · exact coefficient_2269_1466
  · exact coefficient_2269_1504
  · exact coefficient_2269_1538
  · exact coefficient_2269_1979
  · exact coefficient_2269_2174
  · exact coefficient_2269_2269

theorem coverage_row2269 :
    checkPairCoverage directData pair2269 = true := by
  apply row_coverage_of_columns directData pair2269 columns066
    (by rw [pair_query2269.xor, columns_query066])
    ⟨13, by decide⟩
  exact pair_query2269.decode

theorem row_a063_c064 : integerRowAt 63 64 = true := by
  exact integerRowAt_of_checked 63 64 (by decide) checked_row2269

theorem coverage_a063_c064 : pairCoverageAt 63 64 = true := by
  exact pairCoverageAt_of_checked 63 64 (by decide) coverage_row2269

theorem checked_row2270 :
    checkIntSupportedRow integerGrams directData pair2270 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2270.xor, columns_query098, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2270_0029
  · exact coefficient_2270_0286
  · exact coefficient_2270_0527
  · exact coefficient_2270_0749
  · exact coefficient_2270_0804
  · exact coefficient_2270_0858
  · exact coefficient_2270_0911
  · exact coefficient_2270_0972
  · exact coefficient_2270_1165
  · exact coefficient_2270_1210
  · exact coefficient_2270_1251
  · exact coefficient_2270_1980
  · exact coefficient_2270_2175
  · exact coefficient_2270_2270

theorem coverage_row2270 :
    checkPairCoverage directData pair2270 = true := by
  apply row_coverage_of_columns directData pair2270 columns098
    (by rw [pair_query2270.xor, columns_query098])
    ⟨13, by decide⟩
  exact pair_query2270.decode

theorem row_a063_c065 : integerRowAt 63 65 = true := by
  exact integerRowAt_of_checked 63 65 (by decide) checked_row2270

theorem coverage_a063_c065 : pairCoverageAt 63 65 = true := by
  exact pairCoverageAt_of_checked 63 65 (by decide) coverage_row2270

theorem checked_row2271 :
    checkIntSupportedRow integerGrams directData pair2271 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2271.xor, columns_query096, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2271_0036
  · exact coefficient_2271_0293
  · exact coefficient_2271_0534
  · exact coefficient_2271_0756
  · exact coefficient_2271_0811
  · exact coefficient_2271_0865
  · exact coefficient_2271_0918
  · exact coefficient_2271_0965
  · exact coefficient_2271_1158
  · exact coefficient_2271_1203
  · exact coefficient_2271_1244
  · exact coefficient_2271_1981
  · exact coefficient_2271_2176
  · exact coefficient_2271_2271

theorem coverage_row2271 :
    checkPairCoverage directData pair2271 = true := by
  apply row_coverage_of_columns directData pair2271 columns096
    (by rw [pair_query2271.xor, columns_query096])
    ⟨13, by decide⟩
  exact pair_query2271.decode

theorem row_a063_c066 : integerRowAt 63 66 = true := by
  exact integerRowAt_of_checked 63 66 (by decide) checked_row2271

theorem coverage_a063_c066 : pairCoverageAt 63 66 = true := by
  exact pairCoverageAt_of_checked 63 66 (by decide) coverage_row2271

theorem rowsAt063 (c : CoeffIndex) : integerRowAt 63 c = true := by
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
  · rfl
  · exact row_a063_c063
  · exact row_a063_c064
  · exact row_a063_c065
  · exact row_a063_c066

theorem rowsFirst063 : allFin 67 (integerRowAt 63) = true :=
  allFin_complete 67 _ rowsAt063

theorem coverageAt063 (c : CoeffIndex) : pairCoverageAt 63 c = true := by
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
  · rfl
  · exact coverage_a063_c063
  · exact coverage_a063_c064
  · exact coverage_a063_c065
  · exact coverage_a063_c066

theorem coverageFirst063 : allFin 67 (pairCoverageAt 63) = true :=
  allFin_complete 67 _ coverageAt063

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
