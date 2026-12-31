/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/Rows02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a034_c066 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/Rows02.row_a034_c066
   digest: Exact row_a034_c066 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch001
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch003
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch004
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch006
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch007
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch009
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch010
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch011
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch012
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch014
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch015
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch016
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.ColumnBatches.Batch017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1749 :
    checkIntSupportedRow integerGrams directData pair1749 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1749.xor, columns_query020, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1749_0061
  · exact coefficient_1749_0315
  · exact coefficient_1749_0378
  · exact coefficient_1749_0440
  · exact coefficient_1749_0501
  · exact coefficient_1749_0563
  · exact coefficient_1749_0788
  · exact coefficient_1749_1194
  · exact coefficient_1749_1496
  · exact coefficient_1749_1749
  · exact coefficient_1749_1827
  · exact coefficient_1749_1933
  · exact coefficient_1749_1964
  · exact coefficient_1749_1987

theorem coverage_row1749 :
    checkPairCoverage directData pair1749 = true := by
  apply row_coverage_of_columns directData pair1749 columns020
    (by rw [pair_query1749.xor, columns_query020])
    ⟨9, by decide⟩
  exact pair_query1749.decode

theorem row_a034_c066 : integerRowAt 34 66 = true := by
  exact integerRowAt_of_checked 34 66 (by decide) checked_row1749

theorem coverage_a034_c066 : pairCoverageAt 34 66 = true := by
  exact pairCoverageAt_of_checked 34 66 (by decide) coverage_row1749

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
