/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a050_c064 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/Rows01.row_a050_c064
   digest: Exact row_a050_c064 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2139 :
    checkIntSupportedRow integerGrams directData pair2139 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2139.xor, columns_query131, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2139_0239
  · exact coefficient_2139_0976
  · exact coefficient_2139_1025
  · exact coefficient_2139_1073
  · exact coefficient_2139_1120
  · exact coefficient_2139_1437
  · exact coefficient_2139_1695
  · exact coefficient_2139_2139
  · exact coefficient_2139_2193

theorem coverage_row2139 :
    checkPairCoverage directData pair2139 = true := by
  apply row_coverage_of_columns directData pair2139 columns131
    (by rw [pair_query2139.xor, columns_query131])
    ⟨7, by decide⟩
  exact pair_query2139.decode

theorem row_a050_c064 : integerRowAt 50 64 = true := by
  exact integerRowAt_of_checked 50 64 (by decide) checked_row2139

theorem coverage_a050_c064 : pairCoverageAt 50 64 = true := by
  exact pairCoverageAt_of_checked 50 64 (by decide) coverage_row2139

theorem checked_row2140 :
    checkIntSupportedRow integerGrams directData pair2140 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2140.xor, columns_query163, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2140_0240
  · exact coefficient_2140_1129
  · exact coefficient_2140_1305
  · exact coefficient_2140_1347
  · exact coefficient_2140_1388
  · exact coefficient_2140_1428
  · exact coefficient_2140_1694
  · exact coefficient_2140_2140
  · exact coefficient_2140_2205

theorem coverage_row2140 :
    checkPairCoverage directData pair2140 = true := by
  apply row_coverage_of_columns directData pair2140 columns163
    (by rw [pair_query2140.xor, columns_query163])
    ⟨7, by decide⟩
  exact pair_query2140.decode

theorem row_a050_c065 : integerRowAt 50 65 = true := by
  exact integerRowAt_of_checked 50 65 (by decide) checked_row2140

theorem coverage_a050_c065 : pairCoverageAt 50 65 = true := by
  exact pairCoverageAt_of_checked 50 65 (by decide) coverage_row2140

theorem checked_row2141 :
    checkIntSupportedRow integerGrams directData pair2141 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2141.xor, columns_query161, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2141_0241
  · exact coefficient_2141_1128
  · exact coefficient_2141_1435
  · exact coefficient_2141_1585
  · exact coefficient_2141_1620
  · exact coefficient_2141_1654
  · exact coefficient_2141_1687
  · exact coefficient_2141_2141
  · exact coefficient_2141_2216

theorem coverage_row2141 :
    checkPairCoverage directData pair2141 = true := by
  apply row_coverage_of_columns directData pair2141 columns161
    (by rw [pair_query2141.xor, columns_query161])
    ⟨7, by decide⟩
  exact pair_query2141.decode

theorem row_a050_c066 : integerRowAt 50 66 = true := by
  exact integerRowAt_of_checked 50 66 (by decide) checked_row2141

theorem coverage_a050_c066 : pairCoverageAt 50 66 = true := by
  exact pairCoverageAt_of_checked 50 66 (by decide) coverage_row2141

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
