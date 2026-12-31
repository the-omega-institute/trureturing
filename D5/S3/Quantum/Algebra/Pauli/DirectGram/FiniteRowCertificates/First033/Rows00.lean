/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/Rows00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a033_c033 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/Rows00.row_a033_c033
   digest: Exact row_a033_c033 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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

theorem checked_row1683 :
    checkIntSupportedRow integerGrams directData pair1683 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1683.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1683_0000
  · exact coefficient_1683_0067
  · exact coefficient_1683_0133
  · exact coefficient_1683_0198
  · exact coefficient_1683_0262
  · exact coefficient_1683_0325
  · exact coefficient_1683_0387
  · exact coefficient_1683_0448
  · exact coefficient_1683_0508
  · exact coefficient_1683_0567
  · exact coefficient_1683_0625
  · exact coefficient_1683_0682
  · exact coefficient_1683_0738
  · exact coefficient_1683_0793
  · exact coefficient_1683_0847
  · exact coefficient_1683_0900
  · exact coefficient_1683_0952
  · exact coefficient_1683_1003
  · exact coefficient_1683_1053
  · exact coefficient_1683_1102
  · exact coefficient_1683_1150
  · exact coefficient_1683_1197
  · exact coefficient_1683_1243
  · exact coefficient_1683_1288
  · exact coefficient_1683_1332
  · exact coefficient_1683_1375
  · exact coefficient_1683_1417
  · exact coefficient_1683_1458
  · exact coefficient_1683_1498
  · exact coefficient_1683_1537
  · exact coefficient_1683_1575
  · exact coefficient_1683_1612
  · exact coefficient_1683_1648
  · exact coefficient_1683_1683
  · exact coefficient_1683_1717
  · exact coefficient_1683_1750
  · exact coefficient_1683_1782
  · exact coefficient_1683_1813
  · exact coefficient_1683_1843
  · exact coefficient_1683_1872
  · exact coefficient_1683_1900
  · exact coefficient_1683_1927
  · exact coefficient_1683_1953
  · exact coefficient_1683_1978
  · exact coefficient_1683_2002
  · exact coefficient_1683_2025
  · exact coefficient_1683_2047
  · exact coefficient_1683_2068
  · exact coefficient_1683_2088
  · exact coefficient_1683_2107
  · exact coefficient_1683_2125
  · exact coefficient_1683_2142
  · exact coefficient_1683_2158
  · exact coefficient_1683_2173
  · exact coefficient_1683_2187
  · exact coefficient_1683_2200
  · exact coefficient_1683_2212
  · exact coefficient_1683_2223
  · exact coefficient_1683_2233
  · exact coefficient_1683_2242
  · exact coefficient_1683_2250
  · exact coefficient_1683_2257
  · exact coefficient_1683_2263
  · exact coefficient_1683_2268
  · exact coefficient_1683_2272
  · exact coefficient_1683_2275
  · exact coefficient_1683_2277

theorem coverage_row1683 :
    checkPairCoverage directData pair1683 = true := by
  apply row_coverage_of_columns directData pair1683 columns000
    (by rw [pair_query1683.xor, columns_query000])
    ⟨33, by decide⟩
  exact pair_query1683.decode

theorem row_a033_c033 : integerRowAt 33 33 = true := by
  exact integerRowAt_of_checked 33 33 (by decide) checked_row1683

theorem coverage_a033_c033 : pairCoverageAt 33 33 = true := by
  exact pairCoverageAt_of_checked 33 33 (by decide) coverage_row1683

theorem checked_row1684 :
    checkIntSupportedRow integerGrams directData pair1684 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1684.xor, columns_query132, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1684_0007
  · exact coefficient_1684_0072
  · exact coefficient_1684_0136
  · exact coefficient_1684_0199
  · exact coefficient_1684_0515
  · exact coefficient_1684_0572
  · exact coefficient_1684_0628
  · exact coefficient_1684_0683
  · exact coefficient_1684_1103
  · exact coefficient_1684_1418
  · exact coefficient_1684_1684
  · exact coefficient_1684_1901
  · exact coefficient_1684_2126
  · exact coefficient_1684_2251

theorem coverage_row1684 :
    checkPairCoverage directData pair1684 = true := by
  apply row_coverage_of_columns directData pair1684 columns132
    (by rw [pair_query1684.xor, columns_query132])
    ⟨10, by decide⟩
  exact pair_query1684.decode

theorem row_a033_c034 : integerRowAt 33 34 = true := by
  exact integerRowAt_of_checked 33 34 (by decide) checked_row1684

theorem coverage_a033_c034 : pairCoverageAt 33 34 = true := by
  exact pairCoverageAt_of_checked 33 34 (by decide) coverage_row1684

theorem checked_row1685 :
    checkIntSupportedRow integerGrams directData pair1685 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1685.xor, columns_query196, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1685_0011
  · exact coefficient_1685_0076
  · exact coefficient_1685_0140
  · exact coefficient_1685_0203
  · exact coefficient_1685_0273
  · exact coefficient_1685_0334
  · exact coefficient_1685_0394
  · exact coefficient_1685_0453
  · exact coefficient_1685_1104
  · exact coefficient_1685_1419
  · exact coefficient_1685_1685
  · exact coefficient_1685_1902
  · exact coefficient_1685_2127
  · exact coefficient_1685_2252

theorem coverage_row1685 :
    checkPairCoverage directData pair1685 = true := by
  apply row_coverage_of_columns directData pair1685 columns196
    (by rw [pair_query1685.xor, columns_query196])
    ⟨10, by decide⟩
  exact pair_query1685.decode

theorem row_a033_c035 : integerRowAt 33 35 = true := by
  exact integerRowAt_of_checked 33 35 (by decide) checked_row1685

theorem coverage_a033_c035 : pairCoverageAt 33 35 = true := by
  exact pairCoverageAt_of_checked 33 35 (by decide) coverage_row1685

theorem checked_row1686 :
    checkIntSupportedRow integerGrams directData pair1686 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1686.xor, columns_query192, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1686_0015
  · exact coefficient_1686_0080
  · exact coefficient_1686_0144
  · exact coefficient_1686_0207
  · exact coefficient_1686_0269
  · exact coefficient_1686_0330
  · exact coefficient_1686_0390
  · exact coefficient_1686_0449
  · exact coefficient_1686_1105
  · exact coefficient_1686_1420
  · exact coefficient_1686_1686
  · exact coefficient_1686_1903
  · exact coefficient_1686_2128
  · exact coefficient_1686_2253

theorem coverage_row1686 :
    checkPairCoverage directData pair1686 = true := by
  apply row_coverage_of_columns directData pair1686 columns192
    (by rw [pair_query1686.xor, columns_query192])
    ⟨10, by decide⟩
  exact pair_query1686.decode

theorem row_a033_c036 : integerRowAt 33 36 = true := by
  exact integerRowAt_of_checked 33 36 (by decide) checked_row1686

theorem coverage_a033_c036 : pairCoverageAt 33 36 = true := by
  exact pairCoverageAt_of_checked 33 36 (by decide) coverage_row1686

theorem checked_row1687 :
    checkIntSupportedRow integerGrams directData pair1687 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1687.xor, columns_query161, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1687_0241
  · exact coefficient_1687_1128
  · exact coefficient_1687_1435
  · exact coefficient_1687_1585
  · exact coefficient_1687_1620
  · exact coefficient_1687_1654
  · exact coefficient_1687_1687
  · exact coefficient_1687_2141
  · exact coefficient_1687_2216

theorem coverage_row1687 :
    checkPairCoverage directData pair1687 = true := by
  apply row_coverage_of_columns directData pair1687 columns161
    (by rw [pair_query1687.xor, columns_query161])
    ⟨6, by decide⟩
  exact pair_query1687.decode

theorem row_a033_c037 : integerRowAt 33 37 = true := by
  exact integerRowAt_of_checked 33 37 (by decide) checked_row1687

theorem coverage_a033_c037 : pairCoverageAt 33 37 = true := by
  exact pairCoverageAt_of_checked 33 37 (by decide) coverage_row1687

theorem checked_row1688 :
    checkIntSupportedRow integerGrams directData pair1688 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1688.xor, columns_query169, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1688_0177
  · exact coefficient_1688_1080
  · exact coefficient_1688_1394
  · exact coefficient_1688_1584
  · exact coefficient_1688_1621
  · exact coefficient_1688_1653
  · exact coefficient_1688_1688
  · exact coefficient_1688_2124
  · exact coefficient_1688_2215

theorem coverage_row1688 :
    checkPairCoverage directData pair1688 = true := by
  apply row_coverage_of_columns directData pair1688 columns169
    (by rw [pair_query1688.xor, columns_query169])
    ⟨6, by decide⟩
  exact pair_query1688.decode

theorem row_a033_c038 : integerRowAt 33 38 = true := by
  exact integerRowAt_of_checked 33 38 (by decide) checked_row1688

theorem coverage_a033_c038 : pairCoverageAt 33 38 = true := by
  exact pairCoverageAt_of_checked 33 38 (by decide) coverage_row1688

theorem checked_row1689 :
    checkIntSupportedRow integerGrams directData pair1689 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1689.xor, columns_query041, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1689_0112
  · exact coefficient_1689_1031
  · exact coefficient_1689_1352
  · exact coefficient_1689_1583
  · exact coefficient_1689_1618
  · exact coefficient_1689_1656
  · exact coefficient_1689_1689
  · exact coefficient_1689_2106
  · exact coefficient_1689_2214

theorem coverage_row1689 :
    checkPairCoverage directData pair1689 = true := by
  apply row_coverage_of_columns directData pair1689 columns041
    (by rw [pair_query1689.xor, columns_query041])
    ⟨6, by decide⟩
  exact pair_query1689.decode

theorem row_a033_c039 : integerRowAt 33 39 = true := by
  exact integerRowAt_of_checked 33 39 (by decide) checked_row1689

theorem coverage_a033_c039 : pairCoverageAt 33 39 = true := by
  exact pairCoverageAt_of_checked 33 39 (by decide) coverage_row1689

theorem checked_row1690 :
    checkIntSupportedRow integerGrams directData pair1690 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1690.xor, columns_query033, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1690_0046
  · exact coefficient_1690_0981
  · exact coefficient_1690_1309
  · exact coefficient_1690_1582
  · exact coefficient_1690_1619
  · exact coefficient_1690_1655
  · exact coefficient_1690_1690
  · exact coefficient_1690_1724
  · exact coefficient_1690_1757
  · exact coefficient_1690_1789
  · exact coefficient_1690_2087
  · exact coefficient_1690_2198
  · exact coefficient_1690_2209
  · exact coefficient_1690_2213

theorem coverage_row1690 :
    checkPairCoverage directData pair1690 = true := by
  apply row_coverage_of_columns directData pair1690 columns033
    (by rw [pair_query1690.xor, columns_query033])
    ⟨6, by decide⟩
  exact pair_query1690.decode

theorem row_a033_c040 : integerRowAt 33 40 = true := by
  exact integerRowAt_of_checked 33 40 (by decide) checked_row1690

theorem coverage_a033_c040 : pairCoverageAt 33 40 = true := by
  exact pairCoverageAt_of_checked 33 40 (by decide) coverage_row1690

theorem checked_row1691 :
    checkIntSupportedRow integerGrams directData pair1691 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1691.xor, columns_query165, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1691_0487
  · exact coefficient_1691_1691
  · exact coefficient_1691_1723

theorem coverage_row1691 :
    checkPairCoverage directData pair1691 = true := by
  apply row_coverage_of_columns directData pair1691 columns165
    (by rw [pair_query1691.xor, columns_query165])
    ⟨1, by decide⟩
  exact pair_query1691.decode

theorem row_a033_c041 : integerRowAt 33 41 = true := by
  exact integerRowAt_of_checked 33 41 (by decide) checked_row1691

theorem coverage_a033_c041 : pairCoverageAt 33 41 = true := by
  exact pairCoverageAt_of_checked 33 41 (by decide) coverage_row1691

theorem checked_row1692 :
    checkIntSupportedRow integerGrams directData pair1692 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1692.xor, columns_query229, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1692_0717
  · exact coefficient_1692_1692
  · exact coefficient_1692_1755

theorem coverage_row1692 :
    checkPairCoverage directData pair1692 = true := by
  apply row_coverage_of_columns directData pair1692 columns229
    (by rw [pair_query1692.xor, columns_query229])
    ⟨1, by decide⟩
  exact pair_query1692.decode

theorem row_a033_c042 : integerRowAt 33 42 = true := by
  exact integerRowAt_of_checked 33 42 (by decide) checked_row1692

theorem coverage_a033_c042 : pairCoverageAt 33 42 = true := by
  exact pairCoverageAt_of_checked 33 42 (by decide) coverage_row1692

theorem checked_row1693 :
    checkIntSupportedRow integerGrams directData pair1693 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1693.xor, columns_query225, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1693_0931
  · exact coefficient_1693_1693
  · exact coefficient_1693_1786

theorem coverage_row1693 :
    checkPairCoverage directData pair1693 = true := by
  apply row_coverage_of_columns directData pair1693 columns225
    (by rw [pair_query1693.xor, columns_query225])
    ⟨1, by decide⟩
  exact pair_query1693.decode

theorem row_a033_c043 : integerRowAt 33 43 = true := by
  exact integerRowAt_of_checked 33 43 (by decide) checked_row1693

theorem coverage_a033_c043 : pairCoverageAt 33 43 = true := by
  exact pairCoverageAt_of_checked 33 43 (by decide) coverage_row1693

theorem checked_row1694 :
    checkIntSupportedRow integerGrams directData pair1694 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1694.xor, columns_query163, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1694_0240
  · exact coefficient_1694_1129
  · exact coefficient_1694_1305
  · exact coefficient_1694_1347
  · exact coefficient_1694_1388
  · exact coefficient_1694_1428
  · exact coefficient_1694_1694
  · exact coefficient_1694_2140
  · exact coefficient_1694_2205

theorem coverage_row1694 :
    checkPairCoverage directData pair1694 = true := by
  apply row_coverage_of_columns directData pair1694 columns163
    (by rw [pair_query1694.xor, columns_query163])
    ⟨6, by decide⟩
  exact pair_query1694.decode

theorem row_a033_c044 : integerRowAt 33 44 = true := by
  exact integerRowAt_of_checked 33 44 (by decide) checked_row1694

theorem coverage_a033_c044 : pairCoverageAt 33 44 = true := by
  exact pairCoverageAt_of_checked 33 44 (by decide) coverage_row1694

theorem checked_row1695 :
    checkIntSupportedRow integerGrams directData pair1695 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1695.xor, columns_query131, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1695_0239
  · exact coefficient_1695_0976
  · exact coefficient_1695_1025
  · exact coefficient_1695_1073
  · exact coefficient_1695_1120
  · exact coefficient_1695_1437
  · exact coefficient_1695_1695
  · exact coefficient_1695_2139
  · exact coefficient_1695_2193

theorem coverage_row1695 :
    checkPairCoverage directData pair1695 = true := by
  apply row_coverage_of_columns directData pair1695 columns131
    (by rw [pair_query1695.xor, columns_query131])
    ⟨6, by decide⟩
  exact pair_query1695.decode

theorem row_a033_c045 : integerRowAt 33 45 = true := by
  exact integerRowAt_of_checked 33 45 (by decide) checked_row1695

theorem coverage_a033_c045 : pairCoverageAt 33 45 = true := by
  exact pairCoverageAt_of_checked 33 45 (by decide) coverage_row1695

theorem checked_row1696 :
    checkIntSupportedRow integerGrams directData pair1696 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1696.xor, columns_query129, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1696_0040
  · exact coefficient_1696_0105
  · exact coefficient_1696_0169
  · exact coefficient_1696_0232
  · exact coefficient_1696_0482
  · exact coefficient_1696_0713
  · exact coefficient_1696_0928
  · exact coefficient_1696_1127
  · exact coefficient_1696_1436
  · exact coefficient_1696_1696
  · exact coefficient_1696_2081
  · exact coefficient_1696_2099
  · exact coefficient_1696_2116
  · exact coefficient_1696_2132

theorem coverage_row1696 :
    checkPairCoverage directData pair1696 = true := by
  apply row_coverage_of_columns directData pair1696 columns129
    (by rw [pair_query1696.xor, columns_query129])
    ⟨9, by decide⟩
  exact pair_query1696.decode

theorem row_a033_c046 : integerRowAt 33 46 = true := by
  exact integerRowAt_of_checked 33 46 (by decide) checked_row1696

theorem coverage_a033_c046 : pairCoverageAt 33 46 = true := by
  exact pairCoverageAt_of_checked 33 46 (by decide) coverage_row1696

theorem checked_row1697 :
    checkIntSupportedRow integerGrams directData pair1697 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1697.xor, columns_query177, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1697_0251
  · exact coefficient_1697_1138
  · exact coefficient_1697_1445
  · exact coefficient_1697_1595
  · exact coefficient_1697_1630
  · exact coefficient_1697_1664
  · exact coefficient_1697_1697
  · exact coefficient_1697_1926
  · exact coefficient_1697_2061

theorem coverage_row1697 :
    checkPairCoverage directData pair1697 = true := by
  apply row_coverage_of_columns directData pair1697 columns177
    (by rw [pair_query1697.xor, columns_query177])
    ⟨6, by decide⟩
  exact pair_query1697.decode

theorem row_a033_c047 : integerRowAt 33 47 = true := by
  exact integerRowAt_of_checked 33 47 (by decide) checked_row1697

theorem coverage_a033_c047 : pairCoverageAt 33 47 = true := by
  exact pairCoverageAt_of_checked 33 47 (by decide) coverage_row1697

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
