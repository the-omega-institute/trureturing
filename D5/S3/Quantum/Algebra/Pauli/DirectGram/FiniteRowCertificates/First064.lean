/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First064
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst064 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First064.rowsFirst064
   digest: Exact rowsFirst064 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First064.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2272 :
    checkIntSupportedRow integerGrams directData pair2272 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2272.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2272_0000
  · exact coefficient_2272_0067
  · exact coefficient_2272_0133
  · exact coefficient_2272_0198
  · exact coefficient_2272_0262
  · exact coefficient_2272_0325
  · exact coefficient_2272_0387
  · exact coefficient_2272_0448
  · exact coefficient_2272_0508
  · exact coefficient_2272_0567
  · exact coefficient_2272_0625
  · exact coefficient_2272_0682
  · exact coefficient_2272_0738
  · exact coefficient_2272_0793
  · exact coefficient_2272_0847
  · exact coefficient_2272_0900
  · exact coefficient_2272_0952
  · exact coefficient_2272_1003
  · exact coefficient_2272_1053
  · exact coefficient_2272_1102
  · exact coefficient_2272_1150
  · exact coefficient_2272_1197
  · exact coefficient_2272_1243
  · exact coefficient_2272_1288
  · exact coefficient_2272_1332
  · exact coefficient_2272_1375
  · exact coefficient_2272_1417
  · exact coefficient_2272_1458
  · exact coefficient_2272_1498
  · exact coefficient_2272_1537
  · exact coefficient_2272_1575
  · exact coefficient_2272_1612
  · exact coefficient_2272_1648
  · exact coefficient_2272_1683
  · exact coefficient_2272_1717
  · exact coefficient_2272_1750
  · exact coefficient_2272_1782
  · exact coefficient_2272_1813
  · exact coefficient_2272_1843
  · exact coefficient_2272_1872
  · exact coefficient_2272_1900
  · exact coefficient_2272_1927
  · exact coefficient_2272_1953
  · exact coefficient_2272_1978
  · exact coefficient_2272_2002
  · exact coefficient_2272_2025
  · exact coefficient_2272_2047
  · exact coefficient_2272_2068
  · exact coefficient_2272_2088
  · exact coefficient_2272_2107
  · exact coefficient_2272_2125
  · exact coefficient_2272_2142
  · exact coefficient_2272_2158
  · exact coefficient_2272_2173
  · exact coefficient_2272_2187
  · exact coefficient_2272_2200
  · exact coefficient_2272_2212
  · exact coefficient_2272_2223
  · exact coefficient_2272_2233
  · exact coefficient_2272_2242
  · exact coefficient_2272_2250
  · exact coefficient_2272_2257
  · exact coefficient_2272_2263
  · exact coefficient_2272_2268
  · exact coefficient_2272_2272
  · exact coefficient_2272_2275
  · exact coefficient_2272_2277

theorem coverage_row2272 :
    checkPairCoverage directData pair2272 = true := by
  apply row_coverage_of_columns directData pair2272 columns000
    (by rw [pair_query2272.xor, columns_query000])
    ⟨64, by decide⟩
  exact pair_query2272.decode

theorem row_a064_c064 : integerRowAt 64 64 = true := by
  exact integerRowAt_of_checked 64 64 (by decide) checked_row2272

theorem coverage_a064_c064 : pairCoverageAt 64 64 = true := by
  exact pairCoverageAt_of_checked 64 64 (by decide) coverage_row2272

theorem checked_row2273 :
    checkIntSupportedRow integerGrams directData pair2273 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2273.xor, columns_query032, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2273_0030
  · exact coefficient_2273_0097
  · exact coefficient_2273_0163
  · exact coefficient_2273_0228
  · exact coefficient_2273_0292
  · exact coefficient_2273_0535
  · exact coefficient_2273_0762
  · exact coefficient_2273_0959
  · exact coefficient_2273_1010
  · exact coefficient_2273_1060
  · exact coefficient_2273_1109
  · exact coefficient_2273_1157
  · exact coefficient_2273_1204
  · exact coefficient_2273_1250
  · exact coefficient_2273_1822
  · exact coefficient_2273_2003
  · exact coefficient_2273_2077
  · exact coefficient_2273_2188
  · exact coefficient_2273_2232
  · exact coefficient_2273_2273

theorem coverage_row2273 :
    checkPairCoverage directData pair2273 = true := by
  apply row_coverage_of_columns directData pair2273 columns032
    (by rw [pair_query2273.xor, columns_query032])
    ⟨19, by decide⟩
  exact pair_query2273.decode

theorem row_a064_c065 : integerRowAt 64 65 = true := by
  exact integerRowAt_of_checked 64 65 (by decide) checked_row2273

theorem coverage_a064_c065 : pairCoverageAt 64 65 = true := by
  exact pairCoverageAt_of_checked 64 65 (by decide) coverage_row2273

theorem checked_row2274 :
    checkIntSupportedRow integerGrams directData pair2274 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2274.xor, columns_query034, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2274_0023
  · exact coefficient_2274_0090
  · exact coefficient_2274_0156
  · exact coefficient_2274_0221
  · exact coefficient_2274_0285
  · exact coefficient_2274_0528
  · exact coefficient_2274_0755
  · exact coefficient_2274_0966
  · exact coefficient_2274_1017
  · exact coefficient_2274_1067
  · exact coefficient_2274_1116
  · exact coefficient_2274_1164
  · exact coefficient_2274_1211
  · exact coefficient_2274_1257
  · exact coefficient_2274_1821
  · exact coefficient_2274_2004
  · exact coefficient_2274_2076
  · exact coefficient_2274_2189
  · exact coefficient_2274_2231
  · exact coefficient_2274_2274

theorem coverage_row2274 :
    checkPairCoverage directData pair2274 = true := by
  apply row_coverage_of_columns directData pair2274 columns034
    (by rw [pair_query2274.xor, columns_query034])
    ⟨19, by decide⟩
  exact pair_query2274.decode

theorem row_a064_c066 : integerRowAt 64 66 = true := by
  exact integerRowAt_of_checked 64 66 (by decide) checked_row2274

theorem coverage_a064_c066 : pairCoverageAt 64 66 = true := by
  exact pairCoverageAt_of_checked 64 66 (by decide) coverage_row2274

theorem rowsAt064 (c : CoeffIndex) : integerRowAt 64 c = true := by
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
  · rfl
  · exact row_a064_c064
  · exact row_a064_c065
  · exact row_a064_c066

theorem rowsFirst064 : allFin 67 (integerRowAt 64) = true :=
  allFin_complete 67 _ rowsAt064

theorem coverageAt064 (c : CoeffIndex) : pairCoverageAt 64 c = true := by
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
  · rfl
  · exact coverage_a064_c064
  · exact coverage_a064_c065
  · exact coverage_a064_c066

theorem coverageFirst064 : allFin 67 (pairCoverageAt 64) = true :=
  allFin_complete 67 _ coverageAt064

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
