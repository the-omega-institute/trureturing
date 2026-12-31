/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/Rows02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a029_c062 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/Rows02.row_a029_c062
   digest: Exact row_a029_c062 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch001
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch003
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch004
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch006
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch007
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch009
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch010
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch011
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch012
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch014
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch015
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch016
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch018
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First029.ColumnBatches.Batch019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1570 :
    checkIntSupportedRow integerGrams directData pair1570 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1570.xor, columns_query054, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1570_0323
  · exact coefficient_1570_1196
  · exact coefficient_1570_1326
  · exact coefficient_1570_1488
  · exact coefficient_1570_1533
  · exact coefficient_1570_1570
  · exact coefficient_1570_1747
  · exact coefficient_1570_1941
  · exact coefficient_1570_2031

theorem coverage_row1570 :
    checkPairCoverage directData pair1570 = true := by
  apply row_coverage_of_columns directData pair1570 columns054
    (by rw [pair_query1570.xor, columns_query054])
    ⟨5, by decide⟩
  exact pair_query1570.decode

theorem row_a029_c062 : integerRowAt 29 62 = true := by
  exact integerRowAt_of_checked 29 62 (by decide) checked_row1570

theorem coverage_a029_c062 : pairCoverageAt 29 62 = true := by
  exact pairCoverageAt_of_checked 29 62 (by decide) coverage_row1570

theorem checked_row1571 :
    checkIntSupportedRow integerGrams directData pair1571 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1571.xor, columns_query050, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1571_0065
  · exact coefficient_1571_1002
  · exact coefficient_1571_1322
  · exact coefficient_1571_1366
  · exact coefficient_1571_1409
  · exact coefficient_1571_1451
  · exact coefficient_1571_1492
  · exact coefficient_1571_1532
  · exact coefficient_1571_1571
  · exact coefficient_1571_1609
  · exact coefficient_1571_1831
  · exact coefficient_1571_2014
  · exact coefficient_1571_2027
  · exact coefficient_1571_2055

theorem coverage_row1571 :
    checkPairCoverage directData pair1571 = true := by
  apply row_coverage_of_columns directData pair1571 columns050
    (by rw [pair_query1571.xor, columns_query050])
    ⟨8, by decide⟩
  exact pair_query1571.decode

theorem row_a029_c063 : integerRowAt 29 63 = true := by
  exact integerRowAt_of_checked 29 63 (by decide) checked_row1571

theorem coverage_a029_c063 : pairCoverageAt 29 63 = true := by
  exact pairCoverageAt_of_checked 29 63 (by decide) coverage_row1571

theorem checked_row1572 :
    checkIntSupportedRow integerGrams directData pair1572 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1572.xor, columns_query112, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1572_0792
  · exact coefficient_1572_1286
  · exact coefficient_1572_1572
  · exact coefficient_1572_1608
  · exact coefficient_1572_1745
  · exact coefficient_1572_1776
  · exact coefficient_1572_1803
  · exact coefficient_1572_1991
  · exact coefficient_1572_2054

theorem coverage_row1572 :
    checkPairCoverage directData pair1572 = true := by
  apply row_coverage_of_columns directData pair1572 columns112
    (by rw [pair_query1572.xor, columns_query112])
    ⟨2, by decide⟩
  exact pair_query1572.decode

theorem row_a029_c064 : integerRowAt 29 64 = true := by
  exact integerRowAt_of_checked 29 64 (by decide) checked_row1572

theorem coverage_a029_c064 : pairCoverageAt 29 64 = true := by
  exact pairCoverageAt_of_checked 29 64 (by decide) coverage_row1572

theorem checked_row1573 :
    checkIntSupportedRow integerGrams directData pair1573 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1573.xor, columns_query080, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1573_0063
  · exact coefficient_1573_0320
  · exact coefficient_1573_0561
  · exact coefficient_1573_0783
  · exact coefficient_1573_0838
  · exact coefficient_1573_0892
  · exact coefficient_1573_0945
  · exact coefficient_1573_1285
  · exact coefficient_1573_1573
  · exact coefficient_1573_1812
  · exact coefficient_1573_1829
  · exact coefficient_1573_1938
  · exact coefficient_1573_1962
  · exact coefficient_1573_1982

theorem coverage_row1573 :
    checkPairCoverage directData pair1573 = true := by
  apply row_coverage_of_columns directData pair1573 columns080
    (by rw [pair_query1573.xor, columns_query080])
    ⟨8, by decide⟩
  exact pair_query1573.decode

theorem row_a029_c065 : integerRowAt 29 65 = true := by
  exact integerRowAt_of_checked 29 65 (by decide) checked_row1573

theorem coverage_a029_c065 : pairCoverageAt 29 65 = true := by
  exact pairCoverageAt_of_checked 29 65 (by decide) coverage_row1573

theorem checked_row1574 :
    checkIntSupportedRow integerGrams directData pair1574 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1574.xor, columns_query082, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1574_0790
  · exact coefficient_1574_0999
  · exact coefficient_1574_1192
  · exact coefficient_1574_1237
  · exact coefficient_1574_1278
  · exact coefficient_1574_1574
  · exact coefficient_1574_1811
  · exact coefficient_1574_1989
  · exact coefficient_1574_2011

theorem coverage_row1574 :
    checkPairCoverage directData pair1574 = true := by
  apply row_coverage_of_columns directData pair1574 columns082
    (by rw [pair_query1574.xor, columns_query082])
    ⟨5, by decide⟩
  exact pair_query1574.decode

theorem row_a029_c066 : integerRowAt 29 66 = true := by
  exact integerRowAt_of_checked 29 66 (by decide) checked_row1574

theorem coverage_a029_c066 : pairCoverageAt 29 66 = true := by
  exact pairCoverageAt_of_checked 29 66 (by decide) coverage_row1574

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
