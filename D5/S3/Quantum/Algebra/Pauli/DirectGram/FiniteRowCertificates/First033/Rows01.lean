/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a033_c048 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/Rows01.row_a033_c048
   digest: Exact row_a033_c048 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns29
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1698 :
    checkIntSupportedRow integerGrams directData pair1698 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1698.xor, columns_query185, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1698_0187
  · exact coefficient_1698_1090
  · exact coefficient_1698_1404
  · exact coefficient_1698_1594
  · exact coefficient_1698_1631
  · exact coefficient_1698_1663
  · exact coefficient_1698_1698
  · exact coefficient_1698_1899
  · exact coefficient_1698_2060

theorem coverage_row1698 :
    checkPairCoverage directData pair1698 = true := by
  apply row_coverage_of_columns directData pair1698 columns185
    (by rw [pair_query1698.xor, columns_query185])
    ⟨6, by decide⟩
  exact pair_query1698.decode

theorem row_a033_c048 : integerRowAt 33 48 = true := by
  exact integerRowAt_of_checked 33 48 (by decide) checked_row1698

theorem coverage_a033_c048 : pairCoverageAt 33 48 = true := by
  exact pairCoverageAt_of_checked 33 48 (by decide) coverage_row1698

theorem checked_row1699 :
    checkIntSupportedRow integerGrams directData pair1699 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1699.xor, columns_query057, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1699_0122
  · exact coefficient_1699_1041
  · exact coefficient_1699_1362
  · exact coefficient_1699_1593
  · exact coefficient_1699_1628
  · exact coefficient_1699_1666
  · exact coefficient_1699_1699
  · exact coefficient_1699_1871
  · exact coefficient_1699_2059

theorem coverage_row1699 :
    checkPairCoverage directData pair1699 = true := by
  apply row_coverage_of_columns directData pair1699 columns057
    (by rw [pair_query1699.xor, columns_query057])
    ⟨6, by decide⟩
  exact pair_query1699.decode

theorem row_a033_c049 : integerRowAt 33 49 = true := by
  exact integerRowAt_of_checked 33 49 (by decide) checked_row1699

theorem coverage_a033_c049 : pairCoverageAt 33 49 = true := by
  exact pairCoverageAt_of_checked 33 49 (by decide) coverage_row1699

theorem checked_row1700 :
    checkIntSupportedRow integerGrams directData pair1700 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1700.xor, columns_query049, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1700_0056
  · exact coefficient_1700_0991
  · exact coefficient_1700_1319
  · exact coefficient_1700_1592
  · exact coefficient_1700_1629
  · exact coefficient_1700_1665
  · exact coefficient_1700_1700
  · exact coefficient_1700_1734
  · exact coefficient_1700_1767
  · exact coefficient_1700_1799
  · exact coefficient_1700_1842
  · exact coefficient_1700_2023
  · exact coefficient_1700_2044
  · exact coefficient_1700_2058

theorem coverage_row1700 :
    checkPairCoverage directData pair1700 = true := by
  apply row_coverage_of_columns directData pair1700 columns049
    (by rw [pair_query1700.xor, columns_query049])
    ⟨6, by decide⟩
  exact pair_query1700.decode

theorem row_a033_c050 : integerRowAt 33 50 = true := by
  exact integerRowAt_of_checked 33 50 (by decide) checked_row1700

theorem coverage_a033_c050 : pairCoverageAt 33 50 = true := by
  exact pairCoverageAt_of_checked 33 50 (by decide) coverage_row1700

theorem checked_row1701 :
    checkIntSupportedRow integerGrams directData pair1701 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1701.xor, columns_query181, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1701_0497
  · exact coefficient_1701_1701
  · exact coefficient_1701_1733

theorem coverage_row1701 :
    checkPairCoverage directData pair1701 = true := by
  apply row_coverage_of_columns directData pair1701 columns181
    (by rw [pair_query1701.xor, columns_query181])
    ⟨1, by decide⟩
  exact pair_query1701.decode

theorem row_a033_c051 : integerRowAt 33 51 = true := by
  exact integerRowAt_of_checked 33 51 (by decide) checked_row1701

theorem coverage_a033_c051 : pairCoverageAt 33 51 = true := by
  exact pairCoverageAt_of_checked 33 51 (by decide) coverage_row1701

theorem checked_row1702 :
    checkIntSupportedRow integerGrams directData pair1702 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1702.xor, columns_query245, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1702_0727
  · exact coefficient_1702_1702
  · exact coefficient_1702_1765

theorem coverage_row1702 :
    checkPairCoverage directData pair1702 = true := by
  apply row_coverage_of_columns directData pair1702 columns245
    (by rw [pair_query1702.xor, columns_query245])
    ⟨1, by decide⟩
  exact pair_query1702.decode

theorem row_a033_c052 : integerRowAt 33 52 = true := by
  exact integerRowAt_of_checked 33 52 (by decide) checked_row1702

theorem coverage_a033_c052 : pairCoverageAt 33 52 = true := by
  exact pairCoverageAt_of_checked 33 52 (by decide) coverage_row1702

theorem checked_row1703 :
    checkIntSupportedRow integerGrams directData pair1703 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1703.xor, columns_query241, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1703_0941
  · exact coefficient_1703_1703
  · exact coefficient_1703_1796

theorem coverage_row1703 :
    checkPairCoverage directData pair1703 = true := by
  apply row_coverage_of_columns directData pair1703 columns241
    (by rw [pair_query1703.xor, columns_query241])
    ⟨1, by decide⟩
  exact pair_query1703.decode

theorem row_a033_c053 : integerRowAt 33 53 = true := by
  exact integerRowAt_of_checked 33 53 (by decide) checked_row1703

theorem coverage_a033_c053 : pairCoverageAt 33 53 = true := by
  exact pairCoverageAt_of_checked 33 53 (by decide) coverage_row1703

theorem checked_row1704 :
    checkIntSupportedRow integerGrams directData pair1704 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1704.xor, columns_query179, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1704_0250
  · exact coefficient_1704_1139
  · exact coefficient_1704_1315
  · exact coefficient_1704_1357
  · exact coefficient_1704_1398
  · exact coefficient_1704_1438
  · exact coefficient_1704_1704
  · exact coefficient_1704_1925
  · exact coefficient_1704_2040

theorem coverage_row1704 :
    checkPairCoverage directData pair1704 = true := by
  apply row_coverage_of_columns directData pair1704 columns179
    (by rw [pair_query1704.xor, columns_query179])
    ⟨6, by decide⟩
  exact pair_query1704.decode

theorem row_a033_c054 : integerRowAt 33 54 = true := by
  exact integerRowAt_of_checked 33 54 (by decide) checked_row1704

theorem coverage_a033_c054 : pairCoverageAt 33 54 = true := by
  exact pairCoverageAt_of_checked 33 54 (by decide) coverage_row1704

theorem checked_row1705 :
    checkIntSupportedRow integerGrams directData pair1705 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1705.xor, columns_query147, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1705_0249
  · exact coefficient_1705_0986
  · exact coefficient_1705_1035
  · exact coefficient_1705_1083
  · exact coefficient_1705_1130
  · exact coefficient_1705_1447
  · exact coefficient_1705_1705
  · exact coefficient_1705_1924
  · exact coefficient_1705_2018

theorem coverage_row1705 :
    checkPairCoverage directData pair1705 = true := by
  apply row_coverage_of_columns directData pair1705 columns147
    (by rw [pair_query1705.xor, columns_query147])
    ⟨6, by decide⟩
  exact pair_query1705.decode

theorem row_a033_c055 : integerRowAt 33 55 = true := by
  exact integerRowAt_of_checked 33 55 (by decide) checked_row1705

theorem coverage_a033_c055 : pairCoverageAt 33 55 = true := by
  exact pairCoverageAt_of_checked 33 55 (by decide) coverage_row1705

theorem checked_row1706 :
    checkIntSupportedRow integerGrams directData pair1706 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1706.xor, columns_query145, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1706_0050
  · exact coefficient_1706_0115
  · exact coefficient_1706_0179
  · exact coefficient_1706_0242
  · exact coefficient_1706_0492
  · exact coefficient_1706_0723
  · exact coefficient_1706_0938
  · exact coefficient_1706_1137
  · exact coefficient_1706_1446
  · exact coefficient_1706_1706
  · exact coefficient_1706_1836
  · exact coefficient_1706_1864
  · exact coefficient_1706_1891
  · exact coefficient_1706_1917

theorem coverage_row1706 :
    checkPairCoverage directData pair1706 = true := by
  apply row_coverage_of_columns directData pair1706 columns145
    (by rw [pair_query1706.xor, columns_query145])
    ⟨9, by decide⟩
  exact pair_query1706.decode

theorem row_a033_c056 : integerRowAt 33 56 = true := by
  exact integerRowAt_of_checked 33 56 (by decide) checked_row1706

theorem coverage_a033_c056 : pairCoverageAt 33 56 = true := by
  exact pairCoverageAt_of_checked 33 56 (by decide) coverage_row1706

theorem checked_row1707 :
    checkIntSupportedRow integerGrams directData pair1707 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1707.xor, columns_query176, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1707_0261
  · exact coefficient_1707_1148
  · exact coefficient_1707_1455
  · exact coefficient_1707_1605
  · exact coefficient_1707_1640
  · exact coefficient_1707_1674
  · exact coefficient_1707_1707
  · exact coefficient_1707_1916
  · exact coefficient_1707_2051

theorem coverage_row1707 :
    checkPairCoverage directData pair1707 = true := by
  apply row_coverage_of_columns directData pair1707 columns176
    (by rw [pair_query1707.xor, columns_query176])
    ⟨6, by decide⟩
  exact pair_query1707.decode

theorem row_a033_c057 : integerRowAt 33 57 = true := by
  exact integerRowAt_of_checked 33 57 (by decide) checked_row1707

theorem coverage_a033_c057 : pairCoverageAt 33 57 = true := by
  exact pairCoverageAt_of_checked 33 57 (by decide) coverage_row1707

theorem checked_row1708 :
    checkIntSupportedRow integerGrams directData pair1708 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1708.xor, columns_query184, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1708_0197
  · exact coefficient_1708_1100
  · exact coefficient_1708_1414
  · exact coefficient_1708_1604
  · exact coefficient_1708_1641
  · exact coefficient_1708_1673
  · exact coefficient_1708_1708
  · exact coefficient_1708_1889
  · exact coefficient_1708_2050

theorem coverage_row1708 :
    checkPairCoverage directData pair1708 = true := by
  apply row_coverage_of_columns directData pair1708 columns184
    (by rw [pair_query1708.xor, columns_query184])
    ⟨6, by decide⟩
  exact pair_query1708.decode

theorem row_a033_c058 : integerRowAt 33 58 = true := by
  exact integerRowAt_of_checked 33 58 (by decide) checked_row1708

theorem coverage_a033_c058 : pairCoverageAt 33 58 = true := by
  exact pairCoverageAt_of_checked 33 58 (by decide) coverage_row1708

theorem checked_row1709 :
    checkIntSupportedRow integerGrams directData pair1709 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1709.xor, columns_query056, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1709_0132
  · exact coefficient_1709_1051
  · exact coefficient_1709_1372
  · exact coefficient_1709_1603
  · exact coefficient_1709_1638
  · exact coefficient_1709_1676
  · exact coefficient_1709_1709
  · exact coefficient_1709_1861
  · exact coefficient_1709_2049

theorem coverage_row1709 :
    checkPairCoverage directData pair1709 = true := by
  apply row_coverage_of_columns directData pair1709 columns056
    (by rw [pair_query1709.xor, columns_query056])
    ⟨6, by decide⟩
  exact pair_query1709.decode

theorem row_a033_c059 : integerRowAt 33 59 = true := by
  exact integerRowAt_of_checked 33 59 (by decide) checked_row1709

theorem coverage_a033_c059 : pairCoverageAt 33 59 = true := by
  exact pairCoverageAt_of_checked 33 59 (by decide) coverage_row1709

theorem checked_row1710 :
    checkIntSupportedRow integerGrams directData pair1710 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1710.xor, columns_query048, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1710_0066
  · exact coefficient_1710_1001
  · exact coefficient_1710_1329
  · exact coefficient_1710_1602
  · exact coefficient_1710_1639
  · exact coefficient_1710_1675
  · exact coefficient_1710_1710
  · exact coefficient_1710_1744
  · exact coefficient_1710_1777
  · exact coefficient_1710_1809
  · exact coefficient_1710_1832
  · exact coefficient_1710_2013
  · exact coefficient_1710_2034
  · exact coefficient_1710_2048

theorem coverage_row1710 :
    checkPairCoverage directData pair1710 = true := by
  apply row_coverage_of_columns directData pair1710 columns048
    (by rw [pair_query1710.xor, columns_query048])
    ⟨6, by decide⟩
  exact pair_query1710.decode

theorem row_a033_c060 : integerRowAt 33 60 = true := by
  exact integerRowAt_of_checked 33 60 (by decide) checked_row1710

theorem coverage_a033_c060 : pairCoverageAt 33 60 = true := by
  exact pairCoverageAt_of_checked 33 60 (by decide) coverage_row1710

theorem checked_row1711 :
    checkIntSupportedRow integerGrams directData pair1711 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1711.xor, columns_query180, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1711_0507
  · exact coefficient_1711_1711
  · exact coefficient_1711_1743

theorem coverage_row1711 :
    checkPairCoverage directData pair1711 = true := by
  apply row_coverage_of_columns directData pair1711 columns180
    (by rw [pair_query1711.xor, columns_query180])
    ⟨1, by decide⟩
  exact pair_query1711.decode

theorem row_a033_c061 : integerRowAt 33 61 = true := by
  exact integerRowAt_of_checked 33 61 (by decide) checked_row1711

theorem coverage_a033_c061 : pairCoverageAt 33 61 = true := by
  exact pairCoverageAt_of_checked 33 61 (by decide) coverage_row1711

theorem checked_row1712 :
    checkIntSupportedRow integerGrams directData pair1712 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1712.xor, columns_query244, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1712_0737
  · exact coefficient_1712_1712
  · exact coefficient_1712_1775

theorem coverage_row1712 :
    checkPairCoverage directData pair1712 = true := by
  apply row_coverage_of_columns directData pair1712 columns244
    (by rw [pair_query1712.xor, columns_query244])
    ⟨1, by decide⟩
  exact pair_query1712.decode

theorem row_a033_c062 : integerRowAt 33 62 = true := by
  exact integerRowAt_of_checked 33 62 (by decide) checked_row1712

theorem coverage_a033_c062 : pairCoverageAt 33 62 = true := by
  exact pairCoverageAt_of_checked 33 62 (by decide) coverage_row1712

theorem checked_row1713 :
    checkIntSupportedRow integerGrams directData pair1713 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1713.xor, columns_query240, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1713_0951
  · exact coefficient_1713_1713
  · exact coefficient_1713_1806

theorem coverage_row1713 :
    checkPairCoverage directData pair1713 = true := by
  apply row_coverage_of_columns directData pair1713 columns240
    (by rw [pair_query1713.xor, columns_query240])
    ⟨1, by decide⟩
  exact pair_query1713.decode

theorem row_a033_c063 : integerRowAt 33 63 = true := by
  exact integerRowAt_of_checked 33 63 (by decide) checked_row1713

theorem coverage_a033_c063 : pairCoverageAt 33 63 = true := by
  exact pairCoverageAt_of_checked 33 63 (by decide) coverage_row1713

theorem checked_row1714 :
    checkIntSupportedRow integerGrams directData pair1714 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1714.xor, columns_query178, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1714_0260
  · exact coefficient_1714_1149
  · exact coefficient_1714_1325
  · exact coefficient_1714_1367
  · exact coefficient_1714_1408
  · exact coefficient_1714_1448
  · exact coefficient_1714_1714
  · exact coefficient_1714_1915
  · exact coefficient_1714_2030

theorem coverage_row1714 :
    checkPairCoverage directData pair1714 = true := by
  apply row_coverage_of_columns directData pair1714 columns178
    (by rw [pair_query1714.xor, columns_query178])
    ⟨6, by decide⟩
  exact pair_query1714.decode

theorem row_a033_c064 : integerRowAt 33 64 = true := by
  exact integerRowAt_of_checked 33 64 (by decide) checked_row1714

theorem coverage_a033_c064 : pairCoverageAt 33 64 = true := by
  exact pairCoverageAt_of_checked 33 64 (by decide) coverage_row1714

theorem checked_row1715 :
    checkIntSupportedRow integerGrams directData pair1715 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1715.xor, columns_query146, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1715_0259
  · exact coefficient_1715_0996
  · exact coefficient_1715_1045
  · exact coefficient_1715_1093
  · exact coefficient_1715_1140
  · exact coefficient_1715_1457
  · exact coefficient_1715_1715
  · exact coefficient_1715_1914
  · exact coefficient_1715_2008

theorem coverage_row1715 :
    checkPairCoverage directData pair1715 = true := by
  apply row_coverage_of_columns directData pair1715 columns146
    (by rw [pair_query1715.xor, columns_query146])
    ⟨6, by decide⟩
  exact pair_query1715.decode

theorem row_a033_c065 : integerRowAt 33 65 = true := by
  exact integerRowAt_of_checked 33 65 (by decide) checked_row1715

theorem coverage_a033_c065 : pairCoverageAt 33 65 = true := by
  exact pairCoverageAt_of_checked 33 65 (by decide) coverage_row1715

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
