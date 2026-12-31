/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/Rows02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a032_c065 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/Rows02.row_a032_c065
   digest: Exact row_a032_c065 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch001
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch003
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch004
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch006
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch007
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch009
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch010
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch011
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch012
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch014
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch015
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch016
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First032.ColumnBatches.Batch018
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1681 :
    checkIntSupportedRow integerGrams directData pair1681 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1681.xor, columns_query154, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1681_0195
  · exact coefficient_1681_0995
  · exact coefficient_1681_1046
  · exact coefficient_1681_1092
  · exact coefficient_1681_1141
  · exact coefficient_1681_1416
  · exact coefficient_1681_1681
  · exact coefficient_1681_1887
  · exact coefficient_1681_2007

theorem coverage_row1681 :
    checkPairCoverage directData pair1681 = true := by
  apply row_coverage_of_columns directData pair1681 columns154
    (by rw [pair_query1681.xor, columns_query154])
    ⟨6, by decide⟩
  exact pair_query1681.decode

theorem row_a032_c065 : integerRowAt 32 65 = true := by
  exact integerRowAt_of_checked 32 65 (by decide) checked_row1681

theorem coverage_a032_c065 : pairCoverageAt 32 65 = true := by
  exact pairCoverageAt_of_checked 32 65 (by decide) coverage_row1681

theorem checked_row1682 :
    checkIntSupportedRow integerGrams directData pair1682 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1682.xor, columns_query152, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1682_0059
  · exact coefficient_1682_0126
  · exact coefficient_1682_0188
  · exact coefficient_1682_0253
  · exact coefficient_1682_0442
  · exact coefficient_1682_0677
  · exact coefficient_1682_0896
  · exact coefficient_1682_1099
  · exact coefficient_1682_1415
  · exact coefficient_1682_1682
  · exact coefficient_1682_1825
  · exact coefficient_1682_1855
  · exact coefficient_1682_1880
  · exact coefficient_1682_1908

theorem coverage_row1682 :
    checkPairCoverage directData pair1682 = true := by
  apply row_coverage_of_columns directData pair1682 columns152
    (by rw [pair_query1682.xor, columns_query152])
    ⟨9, by decide⟩
  exact pair_query1682.decode

theorem row_a032_c066 : integerRowAt 32 66 = true := by
  exact integerRowAt_of_checked 32 66 (by decide) checked_row1682

theorem coverage_a032_c066 : pairCoverageAt 32 66 = true := by
  exact pairCoverageAt_of_checked 32 66 (by decide) coverage_row1682

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
