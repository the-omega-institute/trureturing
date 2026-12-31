/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First065
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst065 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First065.rowsFirst065
   digest: Exact rowsFirst065 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First065.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First065.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First065.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First065.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First065.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First065.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First065.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First065.Columns07

/-! Bounded source-only cache/application proposal; no kernel acceptance is claimed. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2275 :
    checkIntSupportedRow integerGrams directData pair2275 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2275.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2275_0000
  · exact coefficient_2275_0067
  · exact coefficient_2275_0133
  · exact coefficient_2275_0198
  · exact coefficient_2275_0262
  · exact coefficient_2275_0325
  · exact coefficient_2275_0387
  · exact coefficient_2275_0448
  · exact coefficient_2275_0508
  · exact coefficient_2275_0567
  · exact coefficient_2275_0625
  · exact coefficient_2275_0682
  · exact coefficient_2275_0738
  · exact coefficient_2275_0793
  · exact coefficient_2275_0847
  · exact coefficient_2275_0900
  · exact coefficient_2275_0952
  · exact coefficient_2275_1003
  · exact coefficient_2275_1053
  · exact coefficient_2275_1102
  · exact coefficient_2275_1150
  · exact coefficient_2275_1197
  · exact coefficient_2275_1243
  · exact coefficient_2275_1288
  · exact coefficient_2275_1332
  · exact coefficient_2275_1375
  · exact coefficient_2275_1417
  · exact coefficient_2275_1458
  · exact coefficient_2275_1498
  · exact coefficient_2275_1537
  · exact coefficient_2275_1575
  · exact coefficient_2275_1612
  · exact coefficient_2275_1648
  · exact coefficient_2275_1683
  · exact coefficient_2275_1717
  · exact coefficient_2275_1750
  · exact coefficient_2275_1782
  · exact coefficient_2275_1813
  · exact coefficient_2275_1843
  · exact coefficient_2275_1872
  · exact coefficient_2275_1900
  · exact coefficient_2275_1927
  · exact coefficient_2275_1953
  · exact coefficient_2275_1978
  · exact coefficient_2275_2002
  · exact coefficient_2275_2025
  · exact coefficient_2275_2047
  · exact coefficient_2275_2068
  · exact coefficient_2275_2088
  · exact coefficient_2275_2107
  · exact coefficient_2275_2125
  · exact coefficient_2275_2142
  · exact coefficient_2275_2158
  · exact coefficient_2275_2173
  · exact coefficient_2275_2187
  · exact coefficient_2275_2200
  · exact coefficient_2275_2212
  · exact coefficient_2275_2223
  · exact coefficient_2275_2233
  · exact coefficient_2275_2242
  · exact coefficient_2275_2250
  · exact coefficient_2275_2257
  · exact coefficient_2275_2263
  · exact coefficient_2275_2268
  · exact coefficient_2275_2272
  · exact coefficient_2275_2275
  · exact coefficient_2275_2277

theorem coverage_row2275 :
    checkPairCoverage directData pair2275 = true := by
  apply row_coverage_of_columns directData pair2275 columns000
    (by rw [pair_query2275.xor, columns_query000])
    ⟨65, by decide⟩
  exact pair_query2275.decode

theorem row_a065_c065 :
    integerRowAt 65 65 = true := by
  exact integerRowAt_of_checked 65 65 (by decide) checked_row2275

theorem coverage_a065_c065 :
    pairCoverageAt 65 65 = true := by
  exact pairCoverageAt_of_checked 65 65 (by decide) coverage_row2275

theorem checked_row2276 :
    checkIntSupportedRow integerGrams directData pair2276 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2276.xor, columns_query002, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2276_0016
  · exact coefficient_2276_0083
  · exact coefficient_2276_0149
  · exact coefficient_2276_0214
  · exact coefficient_2276_0278
  · exact coefficient_2276_0521
  · exact coefficient_2276_0748
  · exact coefficient_2276_1295
  · exact coefficient_2276_1339
  · exact coefficient_2276_1382
  · exact coefficient_2276_1424
  · exact coefficient_2276_1465
  · exact coefficient_2276_1505
  · exact coefficient_2276_1544
  · exact coefficient_2276_1820
  · exact coefficient_2276_2026
  · exact coefficient_2276_2075
  · exact coefficient_2276_2201
  · exact coefficient_2276_2230
  · exact coefficient_2276_2276

theorem coverage_row2276 :
    checkPairCoverage directData pair2276 = true := by
  apply row_coverage_of_columns directData pair2276 columns002
    (by rw [pair_query2276.xor, columns_query002])
    ⟨19, by decide⟩
  exact pair_query2276.decode

theorem row_a065_c066 :
    integerRowAt 65 66 = true := by
  exact integerRowAt_of_checked 65 66 (by decide) checked_row2276

theorem coverage_a065_c066 :
    pairCoverageAt 65 66 = true := by
  exact pairCoverageAt_of_checked 65 66 (by decide) coverage_row2276

theorem rowsAt065 (c : CoeffIndex) :
    integerRowAt 65 c = true := by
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
  · rfl
  · exact row_a065_c065
  · exact row_a065_c066

theorem rowsFirst065 : allFin 67 (integerRowAt 65) = true :=
  allFin_complete 67 _ rowsAt065

theorem coverageAt065 (c : CoeffIndex) :
    pairCoverageAt 65 c = true := by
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
  · rfl
  · exact coverage_a065_c065
  · exact coverage_a065_c066

theorem coverageFirst065 : allFin 67 (pairCoverageAt 65) = true :=
  allFin_complete 67 _ coverageAt065

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
