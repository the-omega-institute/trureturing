/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst061 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061.rowsFirst061
   digest: Exact rowsFirst061 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First061.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2257 :
    checkIntSupportedRow integerGrams directData pair2257 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2257.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2257_0000
  · exact coefficient_2257_0067
  · exact coefficient_2257_0133
  · exact coefficient_2257_0198
  · exact coefficient_2257_0262
  · exact coefficient_2257_0325
  · exact coefficient_2257_0387
  · exact coefficient_2257_0448
  · exact coefficient_2257_0508
  · exact coefficient_2257_0567
  · exact coefficient_2257_0625
  · exact coefficient_2257_0682
  · exact coefficient_2257_0738
  · exact coefficient_2257_0793
  · exact coefficient_2257_0847
  · exact coefficient_2257_0900
  · exact coefficient_2257_0952
  · exact coefficient_2257_1003
  · exact coefficient_2257_1053
  · exact coefficient_2257_1102
  · exact coefficient_2257_1150
  · exact coefficient_2257_1197
  · exact coefficient_2257_1243
  · exact coefficient_2257_1288
  · exact coefficient_2257_1332
  · exact coefficient_2257_1375
  · exact coefficient_2257_1417
  · exact coefficient_2257_1458
  · exact coefficient_2257_1498
  · exact coefficient_2257_1537
  · exact coefficient_2257_1575
  · exact coefficient_2257_1612
  · exact coefficient_2257_1648
  · exact coefficient_2257_1683
  · exact coefficient_2257_1717
  · exact coefficient_2257_1750
  · exact coefficient_2257_1782
  · exact coefficient_2257_1813
  · exact coefficient_2257_1843
  · exact coefficient_2257_1872
  · exact coefficient_2257_1900
  · exact coefficient_2257_1927
  · exact coefficient_2257_1953
  · exact coefficient_2257_1978
  · exact coefficient_2257_2002
  · exact coefficient_2257_2025
  · exact coefficient_2257_2047
  · exact coefficient_2257_2068
  · exact coefficient_2257_2088
  · exact coefficient_2257_2107
  · exact coefficient_2257_2125
  · exact coefficient_2257_2142
  · exact coefficient_2257_2158
  · exact coefficient_2257_2173
  · exact coefficient_2257_2187
  · exact coefficient_2257_2200
  · exact coefficient_2257_2212
  · exact coefficient_2257_2223
  · exact coefficient_2257_2233
  · exact coefficient_2257_2242
  · exact coefficient_2257_2250
  · exact coefficient_2257_2257
  · exact coefficient_2257_2263
  · exact coefficient_2257_2268
  · exact coefficient_2257_2272
  · exact coefficient_2257_2275
  · exact coefficient_2257_2277

theorem coverage_row2257 :
    checkPairCoverage directData pair2257 = true := by
  apply row_coverage_of_columns directData pair2257 columns000
    (by rw [pair_query2257.xor, columns_query000])
    ⟨61, by decide⟩
  exact pair_query2257.decode

theorem row_a061_c061 : integerRowAt 61 61 = true := by
  exact integerRowAt_of_checked 61 61 (by decide) checked_row2257

theorem coverage_a061_c061 : pairCoverageAt 61 61 = true := by
  exact pairCoverageAt_of_checked 61 61 (by decide) coverage_row2257

theorem checked_row2258 :
    checkIntSupportedRow integerGrams directData pair2258 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2258.xor, columns_query064, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2258_0012
  · exact coefficient_2258_0079
  · exact coefficient_2258_0145
  · exact coefficient_2258_0210
  · exact coefficient_2258_0266
  · exact coefficient_2258_0329
  · exact coefficient_2258_0391
  · exact coefficient_2258_0452
  · exact coefficient_2258_0958
  · exact coefficient_2258_1151
  · exact coefficient_2258_1294
  · exact coefficient_2258_1459
  · exact coefficient_2258_1581
  · exact coefficient_2258_1718
  · exact coefficient_2258_1819
  · exact coefficient_2258_1928
  · exact coefficient_2258_2074
  · exact coefficient_2258_2143
  · exact coefficient_2258_2229
  · exact coefficient_2258_2258

theorem coverage_row2258 :
    checkPairCoverage directData pair2258 = true := by
  apply row_coverage_of_columns directData pair2258 columns064
    (by rw [pair_query2258.xor, columns_query064])
    ⟨19, by decide⟩
  exact pair_query2258.decode

theorem row_a061_c062 : integerRowAt 61 62 = true := by
  exact integerRowAt_of_checked 61 62 (by decide) checked_row2258

theorem coverage_a061_c062 : pairCoverageAt 61 62 = true := by
  exact pairCoverageAt_of_checked 61 62 (by decide) coverage_row2258

theorem checked_row2259 :
    checkIntSupportedRow integerGrams directData pair2259 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2259.xor, columns_query068, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2259_0008
  · exact coefficient_2259_0075
  · exact coefficient_2259_0141
  · exact coefficient_2259_0206
  · exact coefficient_2259_0270
  · exact coefficient_2259_0333
  · exact coefficient_2259_0395
  · exact coefficient_2259_0456
  · exact coefficient_2259_0957
  · exact coefficient_2259_1152
  · exact coefficient_2259_1293
  · exact coefficient_2259_1460
  · exact coefficient_2259_1580
  · exact coefficient_2259_1719
  · exact coefficient_2259_1818
  · exact coefficient_2259_1929
  · exact coefficient_2259_2073
  · exact coefficient_2259_2144
  · exact coefficient_2259_2228
  · exact coefficient_2259_2259

theorem coverage_row2259 :
    checkPairCoverage directData pair2259 = true := by
  apply row_coverage_of_columns directData pair2259 columns068
    (by rw [pair_query2259.xor, columns_query068])
    ⟨19, by decide⟩
  exact pair_query2259.decode

theorem row_a061_c063 : integerRowAt 61 63 = true := by
  exact integerRowAt_of_checked 61 63 (by decide) checked_row2259

theorem coverage_a061_c063 : pairCoverageAt 61 63 = true := by
  exact pairCoverageAt_of_checked 61 63 (by decide) coverage_row2259

theorem checked_row2260 :
    checkIntSupportedRow integerGrams directData pair2260 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2260.xor, columns_query006, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2260_0020
  · exact coefficient_2260_0274
  · exact coefficient_2260_0337
  · exact coefficient_2260_0399
  · exact coefficient_2260_0460
  · exact coefficient_2260_0522
  · exact coefficient_2260_0747
  · exact coefficient_2260_1299
  · exact coefficient_2260_1461
  · exact coefficient_2260_1506
  · exact coefficient_2260_1543
  · exact coefficient_2260_1930
  · exact coefficient_2260_2145
  · exact coefficient_2260_2260

theorem coverage_row2260 :
    checkPairCoverage directData pair2260 = true := by
  apply row_coverage_of_columns directData pair2260 columns006
    (by rw [pair_query2260.xor, columns_query006])
    ⟨13, by decide⟩
  exact pair_query2260.decode

theorem row_a061_c064 : integerRowAt 61 64 = true := by
  exact integerRowAt_of_checked 61 64 (by decide) checked_row2260

theorem coverage_a061_c064 : pairCoverageAt 61 64 = true := by
  exact pairCoverageAt_of_checked 61 64 (by decide) coverage_row2260

theorem checked_row2261 :
    checkIntSupportedRow integerGrams directData pair2261 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2261.xor, columns_query038, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2261_0027
  · exact coefficient_2261_0281
  · exact coefficient_2261_0344
  · exact coefficient_2261_0406
  · exact coefficient_2261_0467
  · exact coefficient_2261_0529
  · exact coefficient_2261_0754
  · exact coefficient_2261_0970
  · exact coefficient_2261_1160
  · exact coefficient_2261_1212
  · exact coefficient_2261_1256
  · exact coefficient_2261_1931
  · exact coefficient_2261_2146
  · exact coefficient_2261_2261

theorem coverage_row2261 :
    checkPairCoverage directData pair2261 = true := by
  apply row_coverage_of_columns directData pair2261 columns038
    (by rw [pair_query2261.xor, columns_query038])
    ⟨13, by decide⟩
  exact pair_query2261.decode

theorem row_a061_c065 : integerRowAt 61 65 = true := by
  exact integerRowAt_of_checked 61 65 (by decide) checked_row2261

theorem coverage_a061_c065 : pairCoverageAt 61 65 = true := by
  exact pairCoverageAt_of_checked 61 65 (by decide) coverage_row2261

theorem checked_row2262 :
    checkIntSupportedRow integerGrams directData pair2262 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2262.xor, columns_query036, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2262_0034
  · exact coefficient_2262_0288
  · exact coefficient_2262_0351
  · exact coefficient_2262_0413
  · exact coefficient_2262_0474
  · exact coefficient_2262_0536
  · exact coefficient_2262_0761
  · exact coefficient_2262_0963
  · exact coefficient_2262_1153
  · exact coefficient_2262_1205
  · exact coefficient_2262_1249
  · exact coefficient_2262_1932
  · exact coefficient_2262_2147
  · exact coefficient_2262_2262

theorem coverage_row2262 :
    checkPairCoverage directData pair2262 = true := by
  apply row_coverage_of_columns directData pair2262 columns036
    (by rw [pair_query2262.xor, columns_query036])
    ⟨13, by decide⟩
  exact pair_query2262.decode

theorem row_a061_c066 : integerRowAt 61 66 = true := by
  exact integerRowAt_of_checked 61 66 (by decide) checked_row2262

theorem coverage_a061_c066 : pairCoverageAt 61 66 = true := by
  exact pairCoverageAt_of_checked 61 66 (by decide) coverage_row2262

theorem rowsAt061 (c : CoeffIndex) : integerRowAt 61 c = true := by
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
  · exact row_a061_c061
  · exact row_a061_c062
  · exact row_a061_c063
  · exact row_a061_c064
  · exact row_a061_c065
  · exact row_a061_c066

theorem rowsFirst061 : allFin 67 (integerRowAt 61) = true :=
  allFin_complete 67 _ rowsAt061

theorem coverageAt061 (c : CoeffIndex) : pairCoverageAt 61 c = true := by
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
  · exact coverage_a061_c061
  · exact coverage_a061_c062
  · exact coverage_a061_c063
  · exact coverage_a061_c064
  · exact coverage_a061_c065
  · exact coverage_a061_c066

theorem coverageFirst061 : allFin 67 (pairCoverageAt 61) = true :=
  allFin_complete 67 _ coverageAt061

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
