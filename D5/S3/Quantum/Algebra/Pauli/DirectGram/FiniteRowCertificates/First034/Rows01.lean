/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a034_c049 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/Rows01.row_a034_c049
   digest: Exact row_a034_c049 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First034.Columns29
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

theorem checked_row1732 :
    checkIntSupportedRow integerGrams directData pair1732 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1732.xor, columns_query189, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1732_0437
  · exact coefficient_1732_1667
  · exact coefficient_1732_1732

theorem coverage_row1732 :
    checkPairCoverage directData pair1732 = true := by
  apply row_coverage_of_columns directData pair1732 columns189
    (by rw [pair_query1732.xor, columns_query189])
    ⟨2, by decide⟩
  exact pair_query1732.decode

theorem row_a034_c049 : integerRowAt 34 49 = true := by
  exact integerRowAt_of_checked 34 49 (by decide) checked_row1732

theorem coverage_a034_c049 : pairCoverageAt 34 49 = true := by
  exact pairCoverageAt_of_checked 34 49 (by decide) coverage_row1732

theorem checked_row1733 :
    checkIntSupportedRow integerGrams directData pair1733 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1733.xor, columns_query181, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1733_0497
  · exact coefficient_1733_1701
  · exact coefficient_1733_1733

theorem coverage_row1733 :
    checkPairCoverage directData pair1733 = true := by
  apply row_coverage_of_columns directData pair1733 columns181
    (by rw [pair_query1733.xor, columns_query181])
    ⟨2, by decide⟩
  exact pair_query1733.decode

theorem row_a034_c050 : integerRowAt 34 50 = true := by
  exact integerRowAt_of_checked 34 50 (by decide) checked_row1733

theorem coverage_a034_c050 : pairCoverageAt 34 50 = true := by
  exact pairCoverageAt_of_checked 34 50 (by decide) coverage_row1733

theorem checked_row1734 :
    checkIntSupportedRow integerGrams directData pair1734 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1734.xor, columns_query049, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1734_0056
  · exact coefficient_1734_0991
  · exact coefficient_1734_1319
  · exact coefficient_1734_1592
  · exact coefficient_1734_1629
  · exact coefficient_1734_1665
  · exact coefficient_1734_1700
  · exact coefficient_1734_1734
  · exact coefficient_1734_1767
  · exact coefficient_1734_1799
  · exact coefficient_1734_1842
  · exact coefficient_1734_2023
  · exact coefficient_1734_2044
  · exact coefficient_1734_2058

theorem coverage_row1734 :
    checkPairCoverage directData pair1734 = true := by
  apply row_coverage_of_columns directData pair1734 columns049
    (by rw [pair_query1734.xor, columns_query049])
    ⟨7, by decide⟩
  exact pair_query1734.decode

theorem row_a034_c051 : integerRowAt 34 51 = true := by
  exact integerRowAt_of_checked 34 51 (by decide) checked_row1734

theorem coverage_a034_c051 : pairCoverageAt 34 51 = true := by
  exact pairCoverageAt_of_checked 34 51 (by decide) coverage_row1734

theorem checked_row1735 :
    checkIntSupportedRow integerGrams directData pair1735 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1735.xor, columns_query113, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1735_0782
  · exact coefficient_1735_1276
  · exact coefficient_1735_1562
  · exact coefficient_1735_1598
  · exact coefficient_1735_1735
  · exact coefficient_1735_1766
  · exact coefficient_1735_1793
  · exact coefficient_1735_2001
  · exact coefficient_1735_2064

theorem coverage_row1735 :
    checkPairCoverage directData pair1735 = true := by
  apply row_coverage_of_columns directData pair1735 columns113
    (by rw [pair_query1735.xor, columns_query113])
    ⟨4, by decide⟩
  exact pair_query1735.decode

theorem row_a034_c052 : integerRowAt 34 52 = true := by
  exact integerRowAt_of_checked 34 52 (by decide) checked_row1735

theorem coverage_a034_c052 : pairCoverageAt 34 52 = true := by
  exact pairCoverageAt_of_checked 34 52 (by decide) coverage_row1735

theorem checked_row1736 :
    checkIntSupportedRow integerGrams directData pair1736 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1736.xor, columns_query117, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1736_0556
  · exact coefficient_1736_1231
  · exact coefficient_1736_1524
  · exact coefficient_1736_1597
  · exact coefficient_1736_1736
  · exact coefficient_1736_1762
  · exact coefficient_1736_1797
  · exact coefficient_1736_1977
  · exact coefficient_1736_2063

theorem coverage_row1736 :
    checkPairCoverage directData pair1736 = true := by
  apply row_coverage_of_columns directData pair1736 columns117
    (by rw [pair_query1736.xor, columns_query117])
    ⟨4, by decide⟩
  exact pair_query1736.decode

theorem row_a034_c053 : integerRowAt 34 53 = true := by
  exact integerRowAt_of_checked 34 53 (by decide) checked_row1736

theorem coverage_a034_c053 : pairCoverageAt 34 53 = true := by
  exact pairCoverageAt_of_checked 34 53 (by decide) coverage_row1736

theorem checked_row1737 :
    checkIntSupportedRow integerGrams directData pair1737 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1737.xor, columns_query055, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1737_0313
  · exact coefficient_1737_1186
  · exact coefficient_1737_1316
  · exact coefficient_1737_1478
  · exact coefficient_1737_1523
  · exact coefficient_1737_1560
  · exact coefficient_1737_1737
  · exact coefficient_1737_1951
  · exact coefficient_1737_2041

theorem coverage_row1737 :
    checkPairCoverage directData pair1737 = true := by
  apply row_coverage_of_columns directData pair1737 columns055
    (by rw [pair_query1737.xor, columns_query055])
    ⟨6, by decide⟩
  exact pair_query1737.decode

theorem row_a034_c054 : integerRowAt 34 54 = true := by
  exact integerRowAt_of_checked 34 54 (by decide) checked_row1737

theorem coverage_a034_c054 : pairCoverageAt 34 54 = true := by
  exact pairCoverageAt_of_checked 34 54 (by decide) coverage_row1737

theorem checked_row1738 :
    checkIntSupportedRow integerGrams directData pair1738 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1738.xor, columns_query023, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1738_0312
  · exact coefficient_1738_0987
  · exact coefficient_1738_1177
  · exact coefficient_1738_1229
  · exact coefficient_1738_1273
  · exact coefficient_1738_1487
  · exact coefficient_1738_1738
  · exact coefficient_1738_1950
  · exact coefficient_1738_2019

theorem coverage_row1738 :
    checkPairCoverage directData pair1738 = true := by
  apply row_coverage_of_columns directData pair1738 columns023
    (by rw [pair_query1738.xor, columns_query023])
    ⟨6, by decide⟩
  exact pair_query1738.decode

theorem row_a034_c055 : integerRowAt 34 55 = true := by
  exact integerRowAt_of_checked 34 55 (by decide) checked_row1738

theorem coverage_a034_c055 : pairCoverageAt 34 55 = true := by
  exact pairCoverageAt_of_checked 34 55 (by decide) coverage_row1738

theorem checked_row1739 :
    checkIntSupportedRow integerGrams directData pair1739 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1739.xor, columns_query021, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1739_0051
  · exact coefficient_1739_0305
  · exact coefficient_1739_0368
  · exact coefficient_1739_0430
  · exact coefficient_1739_0491
  · exact coefficient_1739_0553
  · exact coefficient_1739_0778
  · exact coefficient_1739_1184
  · exact coefficient_1739_1486
  · exact coefficient_1739_1739
  · exact coefficient_1739_1837
  · exact coefficient_1739_1943
  · exact coefficient_1739_1974
  · exact coefficient_1739_1997

theorem coverage_row1739 :
    checkPairCoverage directData pair1739 = true := by
  apply row_coverage_of_columns directData pair1739 columns021
    (by rw [pair_query1739.xor, columns_query021])
    ⟨9, by decide⟩
  exact pair_query1739.decode

theorem row_a034_c056 : integerRowAt 34 56 = true := by
  exact integerRowAt_of_checked 34 56 (by decide) checked_row1739

theorem coverage_a034_c056 : pairCoverageAt 34 56 = true := by
  exact pairCoverageAt_of_checked 34 56 (by decide) coverage_row1739

theorem checked_row1740 :
    checkIntSupportedRow integerGrams directData pair1740 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1740.xor, columns_query052, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1740_0324
  · exact coefficient_1740_1195
  · exact coefficient_1740_1495
  · exact coefficient_1740_1606
  · exact coefficient_1740_1740
  · exact coefficient_1740_1778
  · exact coefficient_1740_1808
  · exact coefficient_1740_1942
  · exact coefficient_1740_2052

theorem coverage_row1740 :
    checkPairCoverage directData pair1740 = true := by
  apply row_coverage_of_columns directData pair1740 columns052
    (by rw [pair_query1740.xor, columns_query052])
    ⟨4, by decide⟩
  exact pair_query1740.decode

theorem row_a034_c057 : integerRowAt 34 57 = true := by
  exact integerRowAt_of_checked 34 57 (by decide) checked_row1740

theorem coverage_a034_c057 : pairCoverageAt 34 57 = true := by
  exact pairCoverageAt_of_checked 34 57 (by decide) coverage_row1740

theorem checked_row1741 :
    checkIntSupportedRow integerGrams directData pair1741 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1741.xor, columns_query060, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1741_0386
  · exact coefficient_1741_1642
  · exact coefficient_1741_1741

theorem coverage_row1741 :
    checkPairCoverage directData pair1741 = true := by
  apply row_coverage_of_columns directData pair1741 columns060
    (by rw [pair_query1741.xor, columns_query060])
    ⟨2, by decide⟩
  exact pair_query1741.decode

theorem row_a034_c058 : integerRowAt 34 58 = true := by
  exact integerRowAt_of_checked 34 58 (by decide) checked_row1741

theorem coverage_a034_c058 : pairCoverageAt 34 58 = true := by
  exact pairCoverageAt_of_checked 34 58 (by decide) coverage_row1741

theorem checked_row1742 :
    checkIntSupportedRow integerGrams directData pair1742 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1742.xor, columns_query188, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1742_0447
  · exact coefficient_1742_1677
  · exact coefficient_1742_1742

theorem coverage_row1742 :
    checkPairCoverage directData pair1742 = true := by
  apply row_coverage_of_columns directData pair1742 columns188
    (by rw [pair_query1742.xor, columns_query188])
    ⟨2, by decide⟩
  exact pair_query1742.decode

theorem row_a034_c059 : integerRowAt 34 59 = true := by
  exact integerRowAt_of_checked 34 59 (by decide) checked_row1742

theorem coverage_a034_c059 : pairCoverageAt 34 59 = true := by
  exact pairCoverageAt_of_checked 34 59 (by decide) coverage_row1742

theorem checked_row1743 :
    checkIntSupportedRow integerGrams directData pair1743 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1743.xor, columns_query180, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1743_0507
  · exact coefficient_1743_1711
  · exact coefficient_1743_1743

theorem coverage_row1743 :
    checkPairCoverage directData pair1743 = true := by
  apply row_coverage_of_columns directData pair1743 columns180
    (by rw [pair_query1743.xor, columns_query180])
    ⟨2, by decide⟩
  exact pair_query1743.decode

theorem row_a034_c060 : integerRowAt 34 60 = true := by
  exact integerRowAt_of_checked 34 60 (by decide) checked_row1743

theorem coverage_a034_c060 : pairCoverageAt 34 60 = true := by
  exact pairCoverageAt_of_checked 34 60 (by decide) coverage_row1743

theorem checked_row1744 :
    checkIntSupportedRow integerGrams directData pair1744 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1744.xor, columns_query048, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1744_0066
  · exact coefficient_1744_1001
  · exact coefficient_1744_1329
  · exact coefficient_1744_1602
  · exact coefficient_1744_1639
  · exact coefficient_1744_1675
  · exact coefficient_1744_1710
  · exact coefficient_1744_1744
  · exact coefficient_1744_1777
  · exact coefficient_1744_1809
  · exact coefficient_1744_1832
  · exact coefficient_1744_2013
  · exact coefficient_1744_2034
  · exact coefficient_1744_2048

theorem coverage_row1744 :
    checkPairCoverage directData pair1744 = true := by
  apply row_coverage_of_columns directData pair1744 columns048
    (by rw [pair_query1744.xor, columns_query048])
    ⟨7, by decide⟩
  exact pair_query1744.decode

theorem row_a034_c061 : integerRowAt 34 61 = true := by
  exact integerRowAt_of_checked 34 61 (by decide) checked_row1744

theorem coverage_a034_c061 : pairCoverageAt 34 61 = true := by
  exact pairCoverageAt_of_checked 34 61 (by decide) coverage_row1744

theorem checked_row1745 :
    checkIntSupportedRow integerGrams directData pair1745 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1745.xor, columns_query112, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1745_0792
  · exact coefficient_1745_1286
  · exact coefficient_1745_1572
  · exact coefficient_1745_1608
  · exact coefficient_1745_1745
  · exact coefficient_1745_1776
  · exact coefficient_1745_1803
  · exact coefficient_1745_1991
  · exact coefficient_1745_2054

theorem coverage_row1745 :
    checkPairCoverage directData pair1745 = true := by
  apply row_coverage_of_columns directData pair1745 columns112
    (by rw [pair_query1745.xor, columns_query112])
    ⟨4, by decide⟩
  exact pair_query1745.decode

theorem row_a034_c062 : integerRowAt 34 62 = true := by
  exact integerRowAt_of_checked 34 62 (by decide) checked_row1745

theorem coverage_a034_c062 : pairCoverageAt 34 62 = true := by
  exact pairCoverageAt_of_checked 34 62 (by decide) coverage_row1745

theorem checked_row1746 :
    checkIntSupportedRow integerGrams directData pair1746 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1746.xor, columns_query116, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1746_0566
  · exact coefficient_1746_1241
  · exact coefficient_1746_1534
  · exact coefficient_1746_1607
  · exact coefficient_1746_1746
  · exact coefficient_1746_1772
  · exact coefficient_1746_1807
  · exact coefficient_1746_1967
  · exact coefficient_1746_2053

theorem coverage_row1746 :
    checkPairCoverage directData pair1746 = true := by
  apply row_coverage_of_columns directData pair1746 columns116
    (by rw [pair_query1746.xor, columns_query116])
    ⟨4, by decide⟩
  exact pair_query1746.decode

theorem row_a034_c063 : integerRowAt 34 63 = true := by
  exact integerRowAt_of_checked 34 63 (by decide) checked_row1746

theorem coverage_a034_c063 : pairCoverageAt 34 63 = true := by
  exact pairCoverageAt_of_checked 34 63 (by decide) coverage_row1746

theorem checked_row1747 :
    checkIntSupportedRow integerGrams directData pair1747 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1747.xor, columns_query054, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1747_0323
  · exact coefficient_1747_1196
  · exact coefficient_1747_1326
  · exact coefficient_1747_1488
  · exact coefficient_1747_1533
  · exact coefficient_1747_1570
  · exact coefficient_1747_1747
  · exact coefficient_1747_1941
  · exact coefficient_1747_2031

theorem coverage_row1747 :
    checkPairCoverage directData pair1747 = true := by
  apply row_coverage_of_columns directData pair1747 columns054
    (by rw [pair_query1747.xor, columns_query054])
    ⟨6, by decide⟩
  exact pair_query1747.decode

theorem row_a034_c064 : integerRowAt 34 64 = true := by
  exact integerRowAt_of_checked 34 64 (by decide) checked_row1747

theorem coverage_a034_c064 : pairCoverageAt 34 64 = true := by
  exact pairCoverageAt_of_checked 34 64 (by decide) coverage_row1747

theorem checked_row1748 :
    checkIntSupportedRow integerGrams directData pair1748 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1748.xor, columns_query022, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1748_0322
  · exact coefficient_1748_0997
  · exact coefficient_1748_1187
  · exact coefficient_1748_1239
  · exact coefficient_1748_1283
  · exact coefficient_1748_1497
  · exact coefficient_1748_1748
  · exact coefficient_1748_1940
  · exact coefficient_1748_2009

theorem coverage_row1748 :
    checkPairCoverage directData pair1748 = true := by
  apply row_coverage_of_columns directData pair1748 columns022
    (by rw [pair_query1748.xor, columns_query022])
    ⟨6, by decide⟩
  exact pair_query1748.decode

theorem row_a034_c065 : integerRowAt 34 65 = true := by
  exact integerRowAt_of_checked 34 65 (by decide) checked_row1748

theorem coverage_a034_c065 : pairCoverageAt 34 65 = true := by
  exact pairCoverageAt_of_checked 34 65 (by decide) coverage_row1748

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
