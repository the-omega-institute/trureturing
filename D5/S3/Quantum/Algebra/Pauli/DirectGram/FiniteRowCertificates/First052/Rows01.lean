/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a052_c066 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/Rows01.row_a052_c066
   digest: Exact row_a052_c066 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch001
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch003
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch004
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch006
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch007
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch009
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.ColumnBatches.Batch010
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2172 :
    checkIntSupportedRow integerGrams directData pair2172 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2172.xor, columns_query101, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2172_0546
  · exact coefficient_2172_1221
  · exact coefficient_2172_1514
  · exact coefficient_2172_1587
  · exact coefficient_2172_1726
  · exact coefficient_2172_1752
  · exact coefficient_2172_1787
  · exact coefficient_2172_2172
  · exact coefficient_2172_2218

theorem coverage_row2172 :
    checkPairCoverage directData pair2172 = true := by
  apply row_coverage_of_columns directData pair2172 columns101
    (by rw [pair_query2172.xor, columns_query101])
    ⟨7, by decide⟩
  exact pair_query2172.decode

theorem row_a052_c066 : integerRowAt 52 66 = true := by
  exact integerRowAt_of_checked 52 66 (by decide) checked_row2172

theorem coverage_a052_c066 : pairCoverageAt 52 66 = true := by
  exact pairCoverageAt_of_checked 52 66 (by decide) coverage_row2172

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
