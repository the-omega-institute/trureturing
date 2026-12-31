/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/Rows00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a034_c034 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/Rows00.row_a034_c034
   digest: Exact row_a034_c034 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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

theorem checked_row1717 :
    checkIntSupportedRow integerGrams directData pair1717 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1717.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1717_0000
  · exact coefficient_1717_0067
  · exact coefficient_1717_0133
  · exact coefficient_1717_0198
  · exact coefficient_1717_0262
  · exact coefficient_1717_0325
  · exact coefficient_1717_0387
  · exact coefficient_1717_0448
  · exact coefficient_1717_0508
  · exact coefficient_1717_0567
  · exact coefficient_1717_0625
  · exact coefficient_1717_0682
  · exact coefficient_1717_0738
  · exact coefficient_1717_0793
  · exact coefficient_1717_0847
  · exact coefficient_1717_0900
  · exact coefficient_1717_0952
  · exact coefficient_1717_1003
  · exact coefficient_1717_1053
  · exact coefficient_1717_1102
  · exact coefficient_1717_1150
  · exact coefficient_1717_1197
  · exact coefficient_1717_1243
  · exact coefficient_1717_1288
  · exact coefficient_1717_1332
  · exact coefficient_1717_1375
  · exact coefficient_1717_1417
  · exact coefficient_1717_1458
  · exact coefficient_1717_1498
  · exact coefficient_1717_1537
  · exact coefficient_1717_1575
  · exact coefficient_1717_1612
  · exact coefficient_1717_1648
  · exact coefficient_1717_1683
  · exact coefficient_1717_1717
  · exact coefficient_1717_1750
  · exact coefficient_1717_1782
  · exact coefficient_1717_1813
  · exact coefficient_1717_1843
  · exact coefficient_1717_1872
  · exact coefficient_1717_1900
  · exact coefficient_1717_1927
  · exact coefficient_1717_1953
  · exact coefficient_1717_1978
  · exact coefficient_1717_2002
  · exact coefficient_1717_2025
  · exact coefficient_1717_2047
  · exact coefficient_1717_2068
  · exact coefficient_1717_2088
  · exact coefficient_1717_2107
  · exact coefficient_1717_2125
  · exact coefficient_1717_2142
  · exact coefficient_1717_2158
  · exact coefficient_1717_2173
  · exact coefficient_1717_2187
  · exact coefficient_1717_2200
  · exact coefficient_1717_2212
  · exact coefficient_1717_2223
  · exact coefficient_1717_2233
  · exact coefficient_1717_2242
  · exact coefficient_1717_2250
  · exact coefficient_1717_2257
  · exact coefficient_1717_2263
  · exact coefficient_1717_2268
  · exact coefficient_1717_2272
  · exact coefficient_1717_2275
  · exact coefficient_1717_2277

theorem coverage_row1717 :
    checkPairCoverage directData pair1717 = true := by
  apply row_coverage_of_columns directData pair1717 columns000
    (by rw [pair_query1717.xor, columns_query000])
    ⟨34, by decide⟩
  exact pair_query1717.decode

theorem row_a034_c034 : integerRowAt 34 34 = true := by
  exact integerRowAt_of_checked 34 34 (by decide) checked_row1717

theorem coverage_a034_c034 : pairCoverageAt 34 34 = true := by
  exact pairCoverageAt_of_checked 34 34 (by decide) coverage_row1717

theorem checked_row1718 :
    checkIntSupportedRow integerGrams directData pair1718 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1718.xor, columns_query064, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1718_0012
  · exact coefficient_1718_0079
  · exact coefficient_1718_0145
  · exact coefficient_1718_0210
  · exact coefficient_1718_0266
  · exact coefficient_1718_0329
  · exact coefficient_1718_0391
  · exact coefficient_1718_0452
  · exact coefficient_1718_0958
  · exact coefficient_1718_1151
  · exact coefficient_1718_1294
  · exact coefficient_1718_1459
  · exact coefficient_1718_1581
  · exact coefficient_1718_1718
  · exact coefficient_1718_1819
  · exact coefficient_1718_1928
  · exact coefficient_1718_2074
  · exact coefficient_1718_2143
  · exact coefficient_1718_2229
  · exact coefficient_1718_2258

theorem coverage_row1718 :
    checkPairCoverage directData pair1718 = true := by
  apply row_coverage_of_columns directData pair1718 columns064
    (by rw [pair_query1718.xor, columns_query064])
    ⟨13, by decide⟩
  exact pair_query1718.decode

theorem row_a034_c035 : integerRowAt 34 35 = true := by
  exact integerRowAt_of_checked 34 35 (by decide) checked_row1718

theorem coverage_a034_c035 : pairCoverageAt 34 35 = true := by
  exact pairCoverageAt_of_checked 34 35 (by decide) coverage_row1718

theorem checked_row1719 :
    checkIntSupportedRow integerGrams directData pair1719 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1719.xor, columns_query068, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1719_0008
  · exact coefficient_1719_0075
  · exact coefficient_1719_0141
  · exact coefficient_1719_0206
  · exact coefficient_1719_0270
  · exact coefficient_1719_0333
  · exact coefficient_1719_0395
  · exact coefficient_1719_0456
  · exact coefficient_1719_0957
  · exact coefficient_1719_1152
  · exact coefficient_1719_1293
  · exact coefficient_1719_1460
  · exact coefficient_1719_1580
  · exact coefficient_1719_1719
  · exact coefficient_1719_1818
  · exact coefficient_1719_1929
  · exact coefficient_1719_2073
  · exact coefficient_1719_2144
  · exact coefficient_1719_2228
  · exact coefficient_1719_2259

theorem coverage_row1719 :
    checkPairCoverage directData pair1719 = true := by
  apply row_coverage_of_columns directData pair1719 columns068
    (by rw [pair_query1719.xor, columns_query068])
    ⟨13, by decide⟩
  exact pair_query1719.decode

theorem row_a034_c036 : integerRowAt 34 36 = true := by
  exact integerRowAt_of_checked 34 36 (by decide) checked_row1719

theorem coverage_a034_c036 : pairCoverageAt 34 36 = true := by
  exact pairCoverageAt_of_checked 34 36 (by decide) coverage_row1719

theorem checked_row1720 :
    checkIntSupportedRow integerGrams directData pair1720 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1720.xor, columns_query037, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1720_0304
  · exact coefficient_1720_1175
  · exact coefficient_1720_1475
  · exact coefficient_1720_1586
  · exact coefficient_1720_1720
  · exact coefficient_1720_1758
  · exact coefficient_1720_1788
  · exact coefficient_1720_2157
  · exact coefficient_1720_2217

theorem coverage_row1720 :
    checkPairCoverage directData pair1720 = true := by
  apply row_coverage_of_columns directData pair1720 columns037
    (by rw [pair_query1720.xor, columns_query037])
    ⟨4, by decide⟩
  exact pair_query1720.decode

theorem row_a034_c037 : integerRowAt 34 37 = true := by
  exact integerRowAt_of_checked 34 37 (by decide) checked_row1720

theorem coverage_a034_c037 : pairCoverageAt 34 37 = true := by
  exact pairCoverageAt_of_checked 34 37 (by decide) coverage_row1720

theorem checked_row1721 :
    checkIntSupportedRow integerGrams directData pair1721 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1721.xor, columns_query045, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1721_0366
  · exact coefficient_1721_1622
  · exact coefficient_1721_1721

theorem coverage_row1721 :
    checkPairCoverage directData pair1721 = true := by
  apply row_coverage_of_columns directData pair1721 columns045
    (by rw [pair_query1721.xor, columns_query045])
    ⟨2, by decide⟩
  exact pair_query1721.decode

theorem row_a034_c038 : integerRowAt 34 38 = true := by
  exact integerRowAt_of_checked 34 38 (by decide) checked_row1721

theorem coverage_a034_c038 : pairCoverageAt 34 38 = true := by
  exact pairCoverageAt_of_checked 34 38 (by decide) coverage_row1721

theorem checked_row1722 :
    checkIntSupportedRow integerGrams directData pair1722 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1722.xor, columns_query173, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1722_0427
  · exact coefficient_1722_1657
  · exact coefficient_1722_1722

theorem coverage_row1722 :
    checkPairCoverage directData pair1722 = true := by
  apply row_coverage_of_columns directData pair1722 columns173
    (by rw [pair_query1722.xor, columns_query173])
    ⟨2, by decide⟩
  exact pair_query1722.decode

theorem row_a034_c039 : integerRowAt 34 39 = true := by
  exact integerRowAt_of_checked 34 39 (by decide) checked_row1722

theorem coverage_a034_c039 : pairCoverageAt 34 39 = true := by
  exact pairCoverageAt_of_checked 34 39 (by decide) coverage_row1722

theorem checked_row1723 :
    checkIntSupportedRow integerGrams directData pair1723 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1723.xor, columns_query165, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1723_0487
  · exact coefficient_1723_1691
  · exact coefficient_1723_1723

theorem coverage_row1723 :
    checkPairCoverage directData pair1723 = true := by
  apply row_coverage_of_columns directData pair1723 columns165
    (by rw [pair_query1723.xor, columns_query165])
    ⟨2, by decide⟩
  exact pair_query1723.decode

theorem row_a034_c040 : integerRowAt 34 40 = true := by
  exact integerRowAt_of_checked 34 40 (by decide) checked_row1723

theorem coverage_a034_c040 : pairCoverageAt 34 40 = true := by
  exact pairCoverageAt_of_checked 34 40 (by decide) coverage_row1723

theorem checked_row1724 :
    checkIntSupportedRow integerGrams directData pair1724 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1724.xor, columns_query033, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1724_0046
  · exact coefficient_1724_0981
  · exact coefficient_1724_1309
  · exact coefficient_1724_1582
  · exact coefficient_1724_1619
  · exact coefficient_1724_1655
  · exact coefficient_1724_1690
  · exact coefficient_1724_1724
  · exact coefficient_1724_1757
  · exact coefficient_1724_1789
  · exact coefficient_1724_2087
  · exact coefficient_1724_2198
  · exact coefficient_1724_2209
  · exact coefficient_1724_2213

theorem coverage_row1724 :
    checkPairCoverage directData pair1724 = true := by
  apply row_coverage_of_columns directData pair1724 columns033
    (by rw [pair_query1724.xor, columns_query033])
    ⟨7, by decide⟩
  exact pair_query1724.decode

theorem row_a034_c041 : integerRowAt 34 41 = true := by
  exact integerRowAt_of_checked 34 41 (by decide) checked_row1724

theorem coverage_a034_c041 : pairCoverageAt 34 41 = true := by
  exact pairCoverageAt_of_checked 34 41 (by decide) coverage_row1724

theorem checked_row1725 :
    checkIntSupportedRow integerGrams directData pair1725 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1725.xor, columns_query097, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1725_0772
  · exact coefficient_1725_1266
  · exact coefficient_1725_1552
  · exact coefficient_1725_1588
  · exact coefficient_1725_1725
  · exact coefficient_1725_1756
  · exact coefficient_1725_1783
  · exact coefficient_1725_2186
  · exact coefficient_1725_2219

theorem coverage_row1725 :
    checkPairCoverage directData pair1725 = true := by
  apply row_coverage_of_columns directData pair1725 columns097
    (by rw [pair_query1725.xor, columns_query097])
    ⟨4, by decide⟩
  exact pair_query1725.decode

theorem row_a034_c042 : integerRowAt 34 42 = true := by
  exact integerRowAt_of_checked 34 42 (by decide) checked_row1725

theorem coverage_a034_c042 : pairCoverageAt 34 42 = true := by
  exact pairCoverageAt_of_checked 34 42 (by decide) coverage_row1725

theorem checked_row1726 :
    checkIntSupportedRow integerGrams directData pair1726 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1726.xor, columns_query101, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1726_0546
  · exact coefficient_1726_1221
  · exact coefficient_1726_1514
  · exact coefficient_1726_1587
  · exact coefficient_1726_1726
  · exact coefficient_1726_1752
  · exact coefficient_1726_1787
  · exact coefficient_1726_2172
  · exact coefficient_1726_2218

theorem coverage_row1726 :
    checkPairCoverage directData pair1726 = true := by
  apply row_coverage_of_columns directData pair1726 columns101
    (by rw [pair_query1726.xor, columns_query101])
    ⟨4, by decide⟩
  exact pair_query1726.decode

theorem row_a034_c043 : integerRowAt 34 43 = true := by
  exact integerRowAt_of_checked 34 43 (by decide) checked_row1726

theorem coverage_a034_c043 : pairCoverageAt 34 43 = true := by
  exact pairCoverageAt_of_checked 34 43 (by decide) coverage_row1726

theorem checked_row1727 :
    checkIntSupportedRow integerGrams directData pair1727 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1727.xor, columns_query039, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1727_0303
  · exact coefficient_1727_1176
  · exact coefficient_1727_1306
  · exact coefficient_1727_1468
  · exact coefficient_1727_1513
  · exact coefficient_1727_1550
  · exact coefficient_1727_1727
  · exact coefficient_1727_2156
  · exact coefficient_1727_2206

theorem coverage_row1727 :
    checkPairCoverage directData pair1727 = true := by
  apply row_coverage_of_columns directData pair1727 columns039
    (by rw [pair_query1727.xor, columns_query039])
    ⟨6, by decide⟩
  exact pair_query1727.decode

theorem row_a034_c044 : integerRowAt 34 44 = true := by
  exact integerRowAt_of_checked 34 44 (by decide) checked_row1727

theorem coverage_a034_c044 : pairCoverageAt 34 44 = true := by
  exact pairCoverageAt_of_checked 34 44 (by decide) coverage_row1727

theorem checked_row1728 :
    checkIntSupportedRow integerGrams directData pair1728 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1728.xor, columns_query007, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1728_0302
  · exact coefficient_1728_0977
  · exact coefficient_1728_1167
  · exact coefficient_1728_1219
  · exact coefficient_1728_1263
  · exact coefficient_1728_1477
  · exact coefficient_1728_1728
  · exact coefficient_1728_2155
  · exact coefficient_1728_2194

theorem coverage_row1728 :
    checkPairCoverage directData pair1728 = true := by
  apply row_coverage_of_columns directData pair1728 columns007
    (by rw [pair_query1728.xor, columns_query007])
    ⟨6, by decide⟩
  exact pair_query1728.decode

theorem row_a034_c045 : integerRowAt 34 45 = true := by
  exact integerRowAt_of_checked 34 45 (by decide) checked_row1728

theorem coverage_a034_c045 : pairCoverageAt 34 45 = true := by
  exact pairCoverageAt_of_checked 34 45 (by decide) coverage_row1728

theorem checked_row1729 :
    checkIntSupportedRow integerGrams directData pair1729 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1729.xor, columns_query005, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1729_0041
  · exact coefficient_1729_0295
  · exact coefficient_1729_0358
  · exact coefficient_1729_0420
  · exact coefficient_1729_0481
  · exact coefficient_1729_0543
  · exact coefficient_1729_0768
  · exact coefficient_1729_1174
  · exact coefficient_1729_1476
  · exact coefficient_1729_1729
  · exact coefficient_1729_2082
  · exact coefficient_1729_2148
  · exact coefficient_1729_2169
  · exact coefficient_1729_2182

theorem coverage_row1729 :
    checkPairCoverage directData pair1729 = true := by
  apply row_coverage_of_columns directData pair1729 columns005
    (by rw [pair_query1729.xor, columns_query005])
    ⟨9, by decide⟩
  exact pair_query1729.decode

theorem row_a034_c046 : integerRowAt 34 46 = true := by
  exact integerRowAt_of_checked 34 46 (by decide) checked_row1729

theorem coverage_a034_c046 : pairCoverageAt 34 46 = true := by
  exact pairCoverageAt_of_checked 34 46 (by decide) coverage_row1729

theorem checked_row1730 :
    checkIntSupportedRow integerGrams directData pair1730 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1730.xor, columns_query053, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1730_0314
  · exact coefficient_1730_1185
  · exact coefficient_1730_1485
  · exact coefficient_1730_1596
  · exact coefficient_1730_1730
  · exact coefficient_1730_1768
  · exact coefficient_1730_1798
  · exact coefficient_1730_1952
  · exact coefficient_1730_2062

theorem coverage_row1730 :
    checkPairCoverage directData pair1730 = true := by
  apply row_coverage_of_columns directData pair1730 columns053
    (by rw [pair_query1730.xor, columns_query053])
    ⟨4, by decide⟩
  exact pair_query1730.decode

theorem row_a034_c047 : integerRowAt 34 47 = true := by
  exact integerRowAt_of_checked 34 47 (by decide) checked_row1730

theorem coverage_a034_c047 : pairCoverageAt 34 47 = true := by
  exact pairCoverageAt_of_checked 34 47 (by decide) coverage_row1730

theorem checked_row1731 :
    checkIntSupportedRow integerGrams directData pair1731 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1731.xor, columns_query061, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1731_0376
  · exact coefficient_1731_1632
  · exact coefficient_1731_1731

theorem coverage_row1731 :
    checkPairCoverage directData pair1731 = true := by
  apply row_coverage_of_columns directData pair1731 columns061
    (by rw [pair_query1731.xor, columns_query061])
    ⟨2, by decide⟩
  exact pair_query1731.decode

theorem row_a034_c048 : integerRowAt 34 48 = true := by
  exact integerRowAt_of_checked 34 48 (by decide) checked_row1731

theorem coverage_a034_c048 : pairCoverageAt 34 48 = true := by
  exact pairCoverageAt_of_checked 34 48 (by decide) coverage_row1731

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
