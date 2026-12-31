/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a035_c051 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/Rows01.row_a035_c051
   digest: Exact row_a035_c051 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First035.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1766 :
    checkIntSupportedRow integerGrams directData pair1766 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1766.xor, columns_query113, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1766_0782
  · exact coefficient_1766_1276
  · exact coefficient_1766_1562
  · exact coefficient_1766_1598
  · exact coefficient_1766_1735
  · exact coefficient_1766_1766
  · exact coefficient_1766_1793
  · exact coefficient_1766_2001
  · exact coefficient_1766_2064

theorem coverage_row1766 :
    checkPairCoverage directData pair1766 = true := by
  apply row_coverage_of_columns directData pair1766 columns113
    (by rw [pair_query1766.xor, columns_query113])
    ⟨5, by decide⟩
  exact pair_query1766.decode

theorem row_a035_c051 : integerRowAt 35 51 = true := by
  exact integerRowAt_of_checked 35 51 (by decide) checked_row1766

theorem coverage_a035_c051 : pairCoverageAt 35 51 = true := by
  exact pairCoverageAt_of_checked 35 51 (by decide) coverage_row1766

theorem checked_row1767 :
    checkIntSupportedRow integerGrams directData pair1767 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1767.xor, columns_query049, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1767_0056
  · exact coefficient_1767_0991
  · exact coefficient_1767_1319
  · exact coefficient_1767_1592
  · exact coefficient_1767_1629
  · exact coefficient_1767_1665
  · exact coefficient_1767_1700
  · exact coefficient_1767_1734
  · exact coefficient_1767_1767
  · exact coefficient_1767_1799
  · exact coefficient_1767_1842
  · exact coefficient_1767_2023
  · exact coefficient_1767_2044
  · exact coefficient_1767_2058

theorem coverage_row1767 :
    checkPairCoverage directData pair1767 = true := by
  apply row_coverage_of_columns directData pair1767 columns049
    (by rw [pair_query1767.xor, columns_query049])
    ⟨8, by decide⟩
  exact pair_query1767.decode

theorem row_a035_c052 : integerRowAt 35 52 = true := by
  exact integerRowAt_of_checked 35 52 (by decide) checked_row1767

theorem coverage_a035_c052 : pairCoverageAt 35 52 = true := by
  exact pairCoverageAt_of_checked 35 52 (by decide) coverage_row1767

theorem checked_row1768 :
    checkIntSupportedRow integerGrams directData pair1768 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1768.xor, columns_query053, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1768_0314
  · exact coefficient_1768_1185
  · exact coefficient_1768_1485
  · exact coefficient_1768_1596
  · exact coefficient_1768_1730
  · exact coefficient_1768_1768
  · exact coefficient_1768_1798
  · exact coefficient_1768_1952
  · exact coefficient_1768_2062

theorem coverage_row1768 :
    checkPairCoverage directData pair1768 = true := by
  apply row_coverage_of_columns directData pair1768 columns053
    (by rw [pair_query1768.xor, columns_query053])
    ⟨5, by decide⟩
  exact pair_query1768.decode

theorem row_a035_c053 : integerRowAt 35 53 = true := by
  exact integerRowAt_of_checked 35 53 (by decide) checked_row1768

theorem coverage_a035_c053 : pairCoverageAt 35 53 = true := by
  exact pairCoverageAt_of_checked 35 53 (by decide) coverage_row1768

theorem checked_row1769 :
    checkIntSupportedRow integerGrams directData pair1769 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1769.xor, columns_query119, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1769_0555
  · exact coefficient_1769_1232
  · exact coefficient_1769_1317
  · exact coefficient_1769_1484
  · exact coefficient_1769_1517
  · exact coefficient_1769_1559
  · exact coefficient_1769_1769
  · exact coefficient_1769_1976
  · exact coefficient_1769_2042

theorem coverage_row1769 :
    checkPairCoverage directData pair1769 = true := by
  apply row_coverage_of_columns directData pair1769 columns119
    (by rw [pair_query1769.xor, columns_query119])
    ⟨6, by decide⟩
  exact pair_query1769.decode

theorem row_a035_c054 : integerRowAt 35 54 = true := by
  exact integerRowAt_of_checked 35 54 (by decide) checked_row1769

theorem coverage_a035_c054 : pairCoverageAt 35 54 = true := by
  exact pairCoverageAt_of_checked 35 54 (by decide) coverage_row1769

theorem checked_row1770 :
    checkIntSupportedRow integerGrams directData pair1770 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1770.xor, columns_query087, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1770_0554
  · exact coefficient_1770_0988
  · exact coefficient_1770_1183
  · exact coefficient_1770_1223
  · exact coefficient_1770_1272
  · exact coefficient_1770_1526
  · exact coefficient_1770_1770
  · exact coefficient_1770_1975
  · exact coefficient_1770_2020

theorem coverage_row1770 :
    checkPairCoverage directData pair1770 = true := by
  apply row_coverage_of_columns directData pair1770 columns087
    (by rw [pair_query1770.xor, columns_query087])
    ⟨6, by decide⟩
  exact pair_query1770.decode

theorem row_a035_c055 : integerRowAt 35 55 = true := by
  exact integerRowAt_of_checked 35 55 (by decide) checked_row1770

theorem coverage_a035_c055 : pairCoverageAt 35 55 = true := by
  exact pairCoverageAt_of_checked 35 55 (by decide) coverage_row1770

theorem checked_row1771 :
    checkIntSupportedRow integerGrams directData pair1771 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1771.xor, columns_query085, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1771_0052
  · exact coefficient_1771_0311
  · exact coefficient_1771_0547
  · exact coefficient_1771_0606
  · exact coefficient_1771_0664
  · exact coefficient_1771_0721
  · exact coefficient_1771_0777
  · exact coefficient_1771_1230
  · exact coefficient_1771_1525
  · exact coefficient_1771_1771
  · exact coefficient_1771_1838
  · exact coefficient_1771_1949
  · exact coefficient_1771_1968
  · exact coefficient_1771_1996

theorem coverage_row1771 :
    checkPairCoverage directData pair1771 = true := by
  apply row_coverage_of_columns directData pair1771 columns085
    (by rw [pair_query1771.xor, columns_query085])
    ⟨9, by decide⟩
  exact pair_query1771.decode

theorem row_a035_c056 : integerRowAt 35 56 = true := by
  exact integerRowAt_of_checked 35 56 (by decide) checked_row1771

theorem coverage_a035_c056 : pairCoverageAt 35 56 = true := by
  exact pairCoverageAt_of_checked 35 56 (by decide) coverage_row1771

theorem checked_row1772 :
    checkIntSupportedRow integerGrams directData pair1772 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1772.xor, columns_query116, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1772_0566
  · exact coefficient_1772_1241
  · exact coefficient_1772_1534
  · exact coefficient_1772_1607
  · exact coefficient_1772_1746
  · exact coefficient_1772_1772
  · exact coefficient_1772_1807
  · exact coefficient_1772_1967
  · exact coefficient_1772_2053

theorem coverage_row1772 :
    checkPairCoverage directData pair1772 = true := by
  apply row_coverage_of_columns directData pair1772 columns116
    (by rw [pair_query1772.xor, columns_query116])
    ⟨5, by decide⟩
  exact pair_query1772.decode

theorem row_a035_c057 : integerRowAt 35 57 = true := by
  exact integerRowAt_of_checked 35 57 (by decide) checked_row1772

theorem coverage_a035_c057 : pairCoverageAt 35 57 = true := by
  exact pairCoverageAt_of_checked 35 57 (by decide) coverage_row1772

theorem checked_row1773 :
    checkIntSupportedRow integerGrams directData pair1773 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1773.xor, columns_query124, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1773_0624
  · exact coefficient_1773_1643
  · exact coefficient_1773_1773

theorem coverage_row1773 :
    checkPairCoverage directData pair1773 = true := by
  apply row_coverage_of_columns directData pair1773 columns124
    (by rw [pair_query1773.xor, columns_query124])
    ⟨2, by decide⟩
  exact pair_query1773.decode

theorem row_a035_c058 : integerRowAt 35 58 = true := by
  exact integerRowAt_of_checked 35 58 (by decide) checked_row1773

theorem coverage_a035_c058 : pairCoverageAt 35 58 = true := by
  exact pairCoverageAt_of_checked 35 58 (by decide) coverage_row1773

theorem checked_row1774 :
    checkIntSupportedRow integerGrams directData pair1774 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1774.xor, columns_query252, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1774_0681
  · exact coefficient_1774_1678
  · exact coefficient_1774_1774

theorem coverage_row1774 :
    checkPairCoverage directData pair1774 = true := by
  apply row_coverage_of_columns directData pair1774 columns252
    (by rw [pair_query1774.xor, columns_query252])
    ⟨2, by decide⟩
  exact pair_query1774.decode

theorem row_a035_c059 : integerRowAt 35 59 = true := by
  exact integerRowAt_of_checked 35 59 (by decide) checked_row1774

theorem coverage_a035_c059 : pairCoverageAt 35 59 = true := by
  exact pairCoverageAt_of_checked 35 59 (by decide) coverage_row1774

theorem checked_row1775 :
    checkIntSupportedRow integerGrams directData pair1775 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1775.xor, columns_query244, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1775_0737
  · exact coefficient_1775_1712
  · exact coefficient_1775_1775

theorem coverage_row1775 :
    checkPairCoverage directData pair1775 = true := by
  apply row_coverage_of_columns directData pair1775 columns244
    (by rw [pair_query1775.xor, columns_query244])
    ⟨2, by decide⟩
  exact pair_query1775.decode

theorem row_a035_c060 : integerRowAt 35 60 = true := by
  exact integerRowAt_of_checked 35 60 (by decide) checked_row1775

theorem coverage_a035_c060 : pairCoverageAt 35 60 = true := by
  exact pairCoverageAt_of_checked 35 60 (by decide) coverage_row1775

theorem checked_row1776 :
    checkIntSupportedRow integerGrams directData pair1776 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1776.xor, columns_query112, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1776_0792
  · exact coefficient_1776_1286
  · exact coefficient_1776_1572
  · exact coefficient_1776_1608
  · exact coefficient_1776_1745
  · exact coefficient_1776_1776
  · exact coefficient_1776_1803
  · exact coefficient_1776_1991
  · exact coefficient_1776_2054

theorem coverage_row1776 :
    checkPairCoverage directData pair1776 = true := by
  apply row_coverage_of_columns directData pair1776 columns112
    (by rw [pair_query1776.xor, columns_query112])
    ⟨5, by decide⟩
  exact pair_query1776.decode

theorem row_a035_c061 : integerRowAt 35 61 = true := by
  exact integerRowAt_of_checked 35 61 (by decide) checked_row1776

theorem coverage_a035_c061 : pairCoverageAt 35 61 = true := by
  exact pairCoverageAt_of_checked 35 61 (by decide) coverage_row1776

theorem checked_row1777 :
    checkIntSupportedRow integerGrams directData pair1777 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1777.xor, columns_query048, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1777_0066
  · exact coefficient_1777_1001
  · exact coefficient_1777_1329
  · exact coefficient_1777_1602
  · exact coefficient_1777_1639
  · exact coefficient_1777_1675
  · exact coefficient_1777_1710
  · exact coefficient_1777_1744
  · exact coefficient_1777_1777
  · exact coefficient_1777_1809
  · exact coefficient_1777_1832
  · exact coefficient_1777_2013
  · exact coefficient_1777_2034
  · exact coefficient_1777_2048

theorem coverage_row1777 :
    checkPairCoverage directData pair1777 = true := by
  apply row_coverage_of_columns directData pair1777 columns048
    (by rw [pair_query1777.xor, columns_query048])
    ⟨8, by decide⟩
  exact pair_query1777.decode

theorem row_a035_c062 : integerRowAt 35 62 = true := by
  exact integerRowAt_of_checked 35 62 (by decide) checked_row1777

theorem coverage_a035_c062 : pairCoverageAt 35 62 = true := by
  exact pairCoverageAt_of_checked 35 62 (by decide) coverage_row1777

theorem checked_row1778 :
    checkIntSupportedRow integerGrams directData pair1778 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1778.xor, columns_query052, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1778_0324
  · exact coefficient_1778_1195
  · exact coefficient_1778_1495
  · exact coefficient_1778_1606
  · exact coefficient_1778_1740
  · exact coefficient_1778_1778
  · exact coefficient_1778_1808
  · exact coefficient_1778_1942
  · exact coefficient_1778_2052

theorem coverage_row1778 :
    checkPairCoverage directData pair1778 = true := by
  apply row_coverage_of_columns directData pair1778 columns052
    (by rw [pair_query1778.xor, columns_query052])
    ⟨5, by decide⟩
  exact pair_query1778.decode

theorem row_a035_c063 : integerRowAt 35 63 = true := by
  exact integerRowAt_of_checked 35 63 (by decide) checked_row1778

theorem coverage_a035_c063 : pairCoverageAt 35 63 = true := by
  exact pairCoverageAt_of_checked 35 63 (by decide) coverage_row1778

theorem checked_row1779 :
    checkIntSupportedRow integerGrams directData pair1779 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1779.xor, columns_query118, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1779_0565
  · exact coefficient_1779_1242
  · exact coefficient_1779_1327
  · exact coefficient_1779_1494
  · exact coefficient_1779_1527
  · exact coefficient_1779_1569
  · exact coefficient_1779_1779
  · exact coefficient_1779_1966
  · exact coefficient_1779_2032

theorem coverage_row1779 :
    checkPairCoverage directData pair1779 = true := by
  apply row_coverage_of_columns directData pair1779 columns118
    (by rw [pair_query1779.xor, columns_query118])
    ⟨6, by decide⟩
  exact pair_query1779.decode

theorem row_a035_c064 : integerRowAt 35 64 = true := by
  exact integerRowAt_of_checked 35 64 (by decide) checked_row1779

theorem coverage_a035_c064 : pairCoverageAt 35 64 = true := by
  exact pairCoverageAt_of_checked 35 64 (by decide) coverage_row1779

theorem checked_row1780 :
    checkIntSupportedRow integerGrams directData pair1780 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1780.xor, columns_query086, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1780_0564
  · exact coefficient_1780_0998
  · exact coefficient_1780_1193
  · exact coefficient_1780_1233
  · exact coefficient_1780_1282
  · exact coefficient_1780_1536
  · exact coefficient_1780_1780
  · exact coefficient_1780_1965
  · exact coefficient_1780_2010

theorem coverage_row1780 :
    checkPairCoverage directData pair1780 = true := by
  apply row_coverage_of_columns directData pair1780 columns086
    (by rw [pair_query1780.xor, columns_query086])
    ⟨6, by decide⟩
  exact pair_query1780.decode

theorem row_a035_c065 : integerRowAt 35 65 = true := by
  exact integerRowAt_of_checked 35 65 (by decide) checked_row1780

theorem coverage_a035_c065 : pairCoverageAt 35 65 = true := by
  exact pairCoverageAt_of_checked 35 65 (by decide) coverage_row1780

theorem checked_row1781 :
    checkIntSupportedRow integerGrams directData pair1781 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1781.xor, columns_query084, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1781_0062
  · exact coefficient_1781_0321
  · exact coefficient_1781_0557
  · exact coefficient_1781_0616
  · exact coefficient_1781_0674
  · exact coefficient_1781_0731
  · exact coefficient_1781_0787
  · exact coefficient_1781_1240
  · exact coefficient_1781_1535
  · exact coefficient_1781_1781
  · exact coefficient_1781_1828
  · exact coefficient_1781_1939
  · exact coefficient_1781_1958
  · exact coefficient_1781_1986

theorem coverage_row1781 :
    checkPairCoverage directData pair1781 = true := by
  apply row_coverage_of_columns directData pair1781 columns084
    (by rw [pair_query1781.xor, columns_query084])
    ⟨9, by decide⟩
  exact pair_query1781.decode

theorem row_a035_c066 : integerRowAt 35 66 = true := by
  exact integerRowAt_of_checked 35 66 (by decide) checked_row1781

theorem coverage_a035_c066 : pairCoverageAt 35 66 = true := by
  exact pairCoverageAt_of_checked 35 66 (by decide) coverage_row1781

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
