/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First036/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a036_c052 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First036/Rows01.row_a036_c052
   digest: Exact row_a036_c052 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First036.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1798 :
    checkIntSupportedRow integerGrams directData pair1798 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1798.xor, columns_query053, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1798_0314
  · exact coefficient_1798_1185
  · exact coefficient_1798_1485
  · exact coefficient_1798_1596
  · exact coefficient_1798_1730
  · exact coefficient_1798_1768
  · exact coefficient_1798_1798
  · exact coefficient_1798_1952
  · exact coefficient_1798_2062

theorem coverage_row1798 :
    checkPairCoverage directData pair1798 = true := by
  apply row_coverage_of_columns directData pair1798 columns053
    (by rw [pair_query1798.xor, columns_query053])
    ⟨6, by decide⟩
  exact pair_query1798.decode

theorem row_a036_c052 : integerRowAt 36 52 = true := by
  exact integerRowAt_of_checked 36 52 (by decide) checked_row1798

theorem coverage_a036_c052 : pairCoverageAt 36 52 = true := by
  exact pairCoverageAt_of_checked 36 52 (by decide) coverage_row1798

theorem checked_row1799 :
    checkIntSupportedRow integerGrams directData pair1799 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1799.xor, columns_query049, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1799_0056
  · exact coefficient_1799_0991
  · exact coefficient_1799_1319
  · exact coefficient_1799_1592
  · exact coefficient_1799_1629
  · exact coefficient_1799_1665
  · exact coefficient_1799_1700
  · exact coefficient_1799_1734
  · exact coefficient_1799_1767
  · exact coefficient_1799_1799
  · exact coefficient_1799_1842
  · exact coefficient_1799_2023
  · exact coefficient_1799_2044
  · exact coefficient_1799_2058

theorem coverage_row1799 :
    checkPairCoverage directData pair1799 = true := by
  apply row_coverage_of_columns directData pair1799 columns049
    (by rw [pair_query1799.xor, columns_query049])
    ⟨9, by decide⟩
  exact pair_query1799.decode

theorem row_a036_c053 : integerRowAt 36 53 = true := by
  exact integerRowAt_of_checked 36 53 (by decide) checked_row1799

theorem coverage_a036_c053 : pairCoverageAt 36 53 = true := by
  exact pairCoverageAt_of_checked 36 53 (by decide) coverage_row1799

theorem checked_row1800 :
    checkIntSupportedRow integerGrams directData pair1800 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1800.xor, columns_query115, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1800_0781
  · exact coefficient_1800_1277
  · exact coefficient_1800_1318
  · exact coefficient_1800_1483
  · exact coefficient_1800_1521
  · exact coefficient_1800_1555
  · exact coefficient_1800_1800
  · exact coefficient_1800_2000
  · exact coefficient_1800_2043

theorem coverage_row1800 :
    checkPairCoverage directData pair1800 = true := by
  apply row_coverage_of_columns directData pair1800 columns115
    (by rw [pair_query1800.xor, columns_query115])
    ⟨6, by decide⟩
  exact pair_query1800.decode

theorem row_a036_c054 : integerRowAt 36 54 = true := by
  exact integerRowAt_of_checked 36 54 (by decide) checked_row1800

theorem coverage_a036_c054 : pairCoverageAt 36 54 = true := by
  exact pairCoverageAt_of_checked 36 54 (by decide) coverage_row1800

theorem checked_row1801 :
    checkIntSupportedRow integerGrams directData pair1801 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1801.xor, columns_query083, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1801_0780
  · exact coefficient_1801_0989
  · exact coefficient_1801_1182
  · exact coefficient_1801_1227
  · exact coefficient_1801_1268
  · exact coefficient_1801_1564
  · exact coefficient_1801_1801
  · exact coefficient_1801_1999
  · exact coefficient_1801_2021

theorem coverage_row1801 :
    checkPairCoverage directData pair1801 = true := by
  apply row_coverage_of_columns directData pair1801 columns083
    (by rw [pair_query1801.xor, columns_query083])
    ⟨6, by decide⟩
  exact pair_query1801.decode

theorem row_a036_c055 : integerRowAt 36 55 = true := by
  exact integerRowAt_of_checked 36 55 (by decide) checked_row1801

theorem coverage_a036_c055 : pairCoverageAt 36 55 = true := by
  exact pairCoverageAt_of_checked 36 55 (by decide) coverage_row1801

theorem checked_row1802 :
    checkIntSupportedRow integerGrams directData pair1802 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1802.xor, columns_query081, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1802_0053
  · exact coefficient_1802_0310
  · exact coefficient_1802_0551
  · exact coefficient_1802_0773
  · exact coefficient_1802_0828
  · exact coefficient_1802_0882
  · exact coefficient_1802_0935
  · exact coefficient_1802_1275
  · exact coefficient_1802_1563
  · exact coefficient_1802_1802
  · exact coefficient_1802_1839
  · exact coefficient_1802_1948
  · exact coefficient_1802_1972
  · exact coefficient_1802_1992

theorem coverage_row1802 :
    checkPairCoverage directData pair1802 = true := by
  apply row_coverage_of_columns directData pair1802 columns081
    (by rw [pair_query1802.xor, columns_query081])
    ⟨9, by decide⟩
  exact pair_query1802.decode

theorem row_a036_c056 : integerRowAt 36 56 = true := by
  exact integerRowAt_of_checked 36 56 (by decide) checked_row1802

theorem coverage_a036_c056 : pairCoverageAt 36 56 = true := by
  exact pairCoverageAt_of_checked 36 56 (by decide) coverage_row1802

theorem checked_row1803 :
    checkIntSupportedRow integerGrams directData pair1803 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1803.xor, columns_query112, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1803_0792
  · exact coefficient_1803_1286
  · exact coefficient_1803_1572
  · exact coefficient_1803_1608
  · exact coefficient_1803_1745
  · exact coefficient_1803_1776
  · exact coefficient_1803_1803
  · exact coefficient_1803_1991
  · exact coefficient_1803_2054

theorem coverage_row1803 :
    checkPairCoverage directData pair1803 = true := by
  apply row_coverage_of_columns directData pair1803 columns112
    (by rw [pair_query1803.xor, columns_query112])
    ⟨6, by decide⟩
  exact pair_query1803.decode

theorem row_a036_c057 : integerRowAt 36 57 = true := by
  exact integerRowAt_of_checked 36 57 (by decide) checked_row1803

theorem coverage_a036_c057 : pairCoverageAt 36 57 = true := by
  exact pairCoverageAt_of_checked 36 57 (by decide) coverage_row1803

theorem checked_row1804 :
    checkIntSupportedRow integerGrams directData pair1804 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1804.xor, columns_query120, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1804_0846
  · exact coefficient_1804_1644
  · exact coefficient_1804_1804

theorem coverage_row1804 :
    checkPairCoverage directData pair1804 = true := by
  apply row_coverage_of_columns directData pair1804 columns120
    (by rw [pair_query1804.xor, columns_query120])
    ⟨2, by decide⟩
  exact pair_query1804.decode

theorem row_a036_c058 : integerRowAt 36 58 = true := by
  exact integerRowAt_of_checked 36 58 (by decide) checked_row1804

theorem coverage_a036_c058 : pairCoverageAt 36 58 = true := by
  exact pairCoverageAt_of_checked 36 58 (by decide) coverage_row1804

theorem checked_row1805 :
    checkIntSupportedRow integerGrams directData pair1805 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1805.xor, columns_query248, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1805_0899
  · exact coefficient_1805_1679
  · exact coefficient_1805_1805

theorem coverage_row1805 :
    checkPairCoverage directData pair1805 = true := by
  apply row_coverage_of_columns directData pair1805 columns248
    (by rw [pair_query1805.xor, columns_query248])
    ⟨2, by decide⟩
  exact pair_query1805.decode

theorem row_a036_c059 : integerRowAt 36 59 = true := by
  exact integerRowAt_of_checked 36 59 (by decide) checked_row1805

theorem coverage_a036_c059 : pairCoverageAt 36 59 = true := by
  exact pairCoverageAt_of_checked 36 59 (by decide) coverage_row1805

theorem checked_row1806 :
    checkIntSupportedRow integerGrams directData pair1806 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1806.xor, columns_query240, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1806_0951
  · exact coefficient_1806_1713
  · exact coefficient_1806_1806

theorem coverage_row1806 :
    checkPairCoverage directData pair1806 = true := by
  apply row_coverage_of_columns directData pair1806 columns240
    (by rw [pair_query1806.xor, columns_query240])
    ⟨2, by decide⟩
  exact pair_query1806.decode

theorem row_a036_c060 : integerRowAt 36 60 = true := by
  exact integerRowAt_of_checked 36 60 (by decide) checked_row1806

theorem coverage_a036_c060 : pairCoverageAt 36 60 = true := by
  exact pairCoverageAt_of_checked 36 60 (by decide) coverage_row1806

theorem checked_row1807 :
    checkIntSupportedRow integerGrams directData pair1807 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1807.xor, columns_query116, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1807_0566
  · exact coefficient_1807_1241
  · exact coefficient_1807_1534
  · exact coefficient_1807_1607
  · exact coefficient_1807_1746
  · exact coefficient_1807_1772
  · exact coefficient_1807_1807
  · exact coefficient_1807_1967
  · exact coefficient_1807_2053

theorem coverage_row1807 :
    checkPairCoverage directData pair1807 = true := by
  apply row_coverage_of_columns directData pair1807 columns116
    (by rw [pair_query1807.xor, columns_query116])
    ⟨6, by decide⟩
  exact pair_query1807.decode

theorem row_a036_c061 : integerRowAt 36 61 = true := by
  exact integerRowAt_of_checked 36 61 (by decide) checked_row1807

theorem coverage_a036_c061 : pairCoverageAt 36 61 = true := by
  exact pairCoverageAt_of_checked 36 61 (by decide) coverage_row1807

theorem checked_row1808 :
    checkIntSupportedRow integerGrams directData pair1808 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1808.xor, columns_query052, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1808_0324
  · exact coefficient_1808_1195
  · exact coefficient_1808_1495
  · exact coefficient_1808_1606
  · exact coefficient_1808_1740
  · exact coefficient_1808_1778
  · exact coefficient_1808_1808
  · exact coefficient_1808_1942
  · exact coefficient_1808_2052

theorem coverage_row1808 :
    checkPairCoverage directData pair1808 = true := by
  apply row_coverage_of_columns directData pair1808 columns052
    (by rw [pair_query1808.xor, columns_query052])
    ⟨6, by decide⟩
  exact pair_query1808.decode

theorem row_a036_c062 : integerRowAt 36 62 = true := by
  exact integerRowAt_of_checked 36 62 (by decide) checked_row1808

theorem coverage_a036_c062 : pairCoverageAt 36 62 = true := by
  exact pairCoverageAt_of_checked 36 62 (by decide) coverage_row1808

theorem checked_row1809 :
    checkIntSupportedRow integerGrams directData pair1809 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1809.xor, columns_query048, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1809_0066
  · exact coefficient_1809_1001
  · exact coefficient_1809_1329
  · exact coefficient_1809_1602
  · exact coefficient_1809_1639
  · exact coefficient_1809_1675
  · exact coefficient_1809_1710
  · exact coefficient_1809_1744
  · exact coefficient_1809_1777
  · exact coefficient_1809_1809
  · exact coefficient_1809_1832
  · exact coefficient_1809_2013
  · exact coefficient_1809_2034
  · exact coefficient_1809_2048

theorem coverage_row1809 :
    checkPairCoverage directData pair1809 = true := by
  apply row_coverage_of_columns directData pair1809 columns048
    (by rw [pair_query1809.xor, columns_query048])
    ⟨9, by decide⟩
  exact pair_query1809.decode

theorem row_a036_c063 : integerRowAt 36 63 = true := by
  exact integerRowAt_of_checked 36 63 (by decide) checked_row1809

theorem coverage_a036_c063 : pairCoverageAt 36 63 = true := by
  exact pairCoverageAt_of_checked 36 63 (by decide) coverage_row1809

theorem checked_row1810 :
    checkIntSupportedRow integerGrams directData pair1810 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1810.xor, columns_query114, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1810_0791
  · exact coefficient_1810_1287
  · exact coefficient_1810_1328
  · exact coefficient_1810_1493
  · exact coefficient_1810_1531
  · exact coefficient_1810_1565
  · exact coefficient_1810_1810
  · exact coefficient_1810_1990
  · exact coefficient_1810_2033

theorem coverage_row1810 :
    checkPairCoverage directData pair1810 = true := by
  apply row_coverage_of_columns directData pair1810 columns114
    (by rw [pair_query1810.xor, columns_query114])
    ⟨6, by decide⟩
  exact pair_query1810.decode

theorem row_a036_c064 : integerRowAt 36 64 = true := by
  exact integerRowAt_of_checked 36 64 (by decide) checked_row1810

theorem coverage_a036_c064 : pairCoverageAt 36 64 = true := by
  exact pairCoverageAt_of_checked 36 64 (by decide) coverage_row1810

theorem checked_row1811 :
    checkIntSupportedRow integerGrams directData pair1811 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1811.xor, columns_query082, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1811_0790
  · exact coefficient_1811_0999
  · exact coefficient_1811_1192
  · exact coefficient_1811_1237
  · exact coefficient_1811_1278
  · exact coefficient_1811_1574
  · exact coefficient_1811_1811
  · exact coefficient_1811_1989
  · exact coefficient_1811_2011

theorem coverage_row1811 :
    checkPairCoverage directData pair1811 = true := by
  apply row_coverage_of_columns directData pair1811 columns082
    (by rw [pair_query1811.xor, columns_query082])
    ⟨6, by decide⟩
  exact pair_query1811.decode

theorem row_a036_c065 : integerRowAt 36 65 = true := by
  exact integerRowAt_of_checked 36 65 (by decide) checked_row1811

theorem coverage_a036_c065 : pairCoverageAt 36 65 = true := by
  exact pairCoverageAt_of_checked 36 65 (by decide) coverage_row1811

theorem checked_row1812 :
    checkIntSupportedRow integerGrams directData pair1812 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1812.xor, columns_query080, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1812_0063
  · exact coefficient_1812_0320
  · exact coefficient_1812_0561
  · exact coefficient_1812_0783
  · exact coefficient_1812_0838
  · exact coefficient_1812_0892
  · exact coefficient_1812_0945
  · exact coefficient_1812_1285
  · exact coefficient_1812_1573
  · exact coefficient_1812_1812
  · exact coefficient_1812_1829
  · exact coefficient_1812_1938
  · exact coefficient_1812_1962
  · exact coefficient_1812_1982

theorem coverage_row1812 :
    checkPairCoverage directData pair1812 = true := by
  apply row_coverage_of_columns directData pair1812 columns080
    (by rw [pair_query1812.xor, columns_query080])
    ⟨9, by decide⟩
  exact pair_query1812.decode

theorem row_a036_c066 : integerRowAt 36 66 = true := by
  exact integerRowAt_of_checked 36 66 (by decide) checked_row1812

theorem coverage_a036_c066 : pairCoverageAt 36 66 = true := by
  exact pairCoverageAt_of_checked 36 66 (by decide) coverage_row1812

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
