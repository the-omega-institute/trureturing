/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/Rows00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a039_c039 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/Rows00.row_a039_c039
   digest: Exact row_a039_c039 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First039.Columns33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1872 :
    checkIntSupportedRow integerGrams directData pair1872 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1872.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1872_0000
  · exact coefficient_1872_0067
  · exact coefficient_1872_0133
  · exact coefficient_1872_0198
  · exact coefficient_1872_0262
  · exact coefficient_1872_0325
  · exact coefficient_1872_0387
  · exact coefficient_1872_0448
  · exact coefficient_1872_0508
  · exact coefficient_1872_0567
  · exact coefficient_1872_0625
  · exact coefficient_1872_0682
  · exact coefficient_1872_0738
  · exact coefficient_1872_0793
  · exact coefficient_1872_0847
  · exact coefficient_1872_0900
  · exact coefficient_1872_0952
  · exact coefficient_1872_1003
  · exact coefficient_1872_1053
  · exact coefficient_1872_1102
  · exact coefficient_1872_1150
  · exact coefficient_1872_1197
  · exact coefficient_1872_1243
  · exact coefficient_1872_1288
  · exact coefficient_1872_1332
  · exact coefficient_1872_1375
  · exact coefficient_1872_1417
  · exact coefficient_1872_1458
  · exact coefficient_1872_1498
  · exact coefficient_1872_1537
  · exact coefficient_1872_1575
  · exact coefficient_1872_1612
  · exact coefficient_1872_1648
  · exact coefficient_1872_1683
  · exact coefficient_1872_1717
  · exact coefficient_1872_1750
  · exact coefficient_1872_1782
  · exact coefficient_1872_1813
  · exact coefficient_1872_1843
  · exact coefficient_1872_1872
  · exact coefficient_1872_1900
  · exact coefficient_1872_1927
  · exact coefficient_1872_1953
  · exact coefficient_1872_1978
  · exact coefficient_1872_2002
  · exact coefficient_1872_2025
  · exact coefficient_1872_2047
  · exact coefficient_1872_2068
  · exact coefficient_1872_2088
  · exact coefficient_1872_2107
  · exact coefficient_1872_2125
  · exact coefficient_1872_2142
  · exact coefficient_1872_2158
  · exact coefficient_1872_2173
  · exact coefficient_1872_2187
  · exact coefficient_1872_2200
  · exact coefficient_1872_2212
  · exact coefficient_1872_2223
  · exact coefficient_1872_2233
  · exact coefficient_1872_2242
  · exact coefficient_1872_2250
  · exact coefficient_1872_2257
  · exact coefficient_1872_2263
  · exact coefficient_1872_2268
  · exact coefficient_1872_2272
  · exact coefficient_1872_2275
  · exact coefficient_1872_2277

theorem coverage_row1872 :
    checkPairCoverage directData pair1872 = true := by
  apply row_coverage_of_columns directData pair1872 columns000
    (by rw [pair_query1872.xor, columns_query000])
    ⟨39, by decide⟩
  exact pair_query1872.decode

theorem row_a039_c039 : integerRowAt 39 39 = true := by
  exact integerRowAt_of_checked 39 39 (by decide) checked_row1872

theorem coverage_a039_c039 : pairCoverageAt 39 39 = true := by
  exact pairCoverageAt_of_checked 39 39 (by decide) coverage_row1872

theorem checked_row1873 :
    checkIntSupportedRow integerGrams directData pair1873 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1873.xor, columns_query008, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1873_0001
  · exact coefficient_1873_0134
  · exact coefficient_1873_0263
  · exact coefficient_1873_0388
  · exact coefficient_1873_0509
  · exact coefficient_1873_0626
  · exact coefficient_1873_0739
  · exact coefficient_1873_0848
  · exact coefficient_1873_0953
  · exact coefficient_1873_1054
  · exact coefficient_1873_1289
  · exact coefficient_1873_1376
  · exact coefficient_1873_1576
  · exact coefficient_1873_1649
  · exact coefficient_1873_1814
  · exact coefficient_1873_1873
  · exact coefficient_1873_2069
  · exact coefficient_1873_2108
  · exact coefficient_1873_2224
  · exact coefficient_1873_2243

theorem coverage_row1873 :
    checkPairCoverage directData pair1873 = true := by
  apply row_coverage_of_columns directData pair1873 columns008
    (by rw [pair_query1873.xor, columns_query008])
    ⟨15, by decide⟩
  exact pair_query1873.decode

theorem row_a039_c040 : integerRowAt 39 40 = true := by
  exact integerRowAt_of_checked 39 40 (by decide) checked_row1873

theorem coverage_a039_c040 : pairCoverageAt 39 40 = true := by
  exact pairCoverageAt_of_checked 39 40 (by decide) coverage_row1873

theorem checked_row1874 :
    checkIntSupportedRow integerGrams directData pair1874 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1874.xor, columns_query140, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1874_0006
  · exact coefficient_1874_0073
  · exact coefficient_1874_0135
  · exact coefficient_1874_0200
  · exact coefficient_1874_0514
  · exact coefficient_1874_0573
  · exact coefficient_1874_0627
  · exact coefficient_1874_0684
  · exact coefficient_1874_1055
  · exact coefficient_1874_1377
  · exact coefficient_1874_1650
  · exact coefficient_1874_1874
  · exact coefficient_1874_2109
  · exact coefficient_1874_2244

theorem coverage_row1874 :
    checkPairCoverage directData pair1874 = true := by
  apply row_coverage_of_columns directData pair1874 columns140
    (by rw [pair_query1874.xor, columns_query140])
    ⟨11, by decide⟩
  exact pair_query1874.decode

theorem row_a039_c041 : integerRowAt 39 41 = true := by
  exact integerRowAt_of_checked 39 41 (by decide) checked_row1874

theorem coverage_a039_c041 : pairCoverageAt 39 41 = true := by
  exact pairCoverageAt_of_checked 39 41 (by decide) coverage_row1874

theorem checked_row1875 :
    checkIntSupportedRow integerGrams directData pair1875 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1875.xor, columns_query204, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1875_0010
  · exact coefficient_1875_0077
  · exact coefficient_1875_0139
  · exact coefficient_1875_0204
  · exact coefficient_1875_0272
  · exact coefficient_1875_0335
  · exact coefficient_1875_0393
  · exact coefficient_1875_0454
  · exact coefficient_1875_1056
  · exact coefficient_1875_1378
  · exact coefficient_1875_1651
  · exact coefficient_1875_1875
  · exact coefficient_1875_2110
  · exact coefficient_1875_2245

theorem coverage_row1875 :
    checkPairCoverage directData pair1875 = true := by
  apply row_coverage_of_columns directData pair1875 columns204
    (by rw [pair_query1875.xor, columns_query204])
    ⟨11, by decide⟩
  exact pair_query1875.decode

theorem row_a039_c042 : integerRowAt 39 42 = true := by
  exact integerRowAt_of_checked 39 42 (by decide) checked_row1875

theorem coverage_a039_c042 : pairCoverageAt 39 42 = true := by
  exact pairCoverageAt_of_checked 39 42 (by decide) coverage_row1875

theorem checked_row1876 :
    checkIntSupportedRow integerGrams directData pair1876 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1876.xor, columns_query200, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1876_0014
  · exact coefficient_1876_0081
  · exact coefficient_1876_0143
  · exact coefficient_1876_0208
  · exact coefficient_1876_0268
  · exact coefficient_1876_0331
  · exact coefficient_1876_0389
  · exact coefficient_1876_0450
  · exact coefficient_1876_1057
  · exact coefficient_1876_1379
  · exact coefficient_1876_1652
  · exact coefficient_1876_1876
  · exact coefficient_1876_2111
  · exact coefficient_1876_2246

theorem coverage_row1876 :
    checkPairCoverage directData pair1876 = true := by
  apply row_coverage_of_columns directData pair1876 columns200
    (by rw [pair_query1876.xor, columns_query200])
    ⟨11, by decide⟩
  exact pair_query1876.decode

theorem row_a039_c043 : integerRowAt 39 43 = true := by
  exact integerRowAt_of_checked 39 43 (by decide) checked_row1876

theorem coverage_a039_c043 : pairCoverageAt 39 43 = true := by
  exact pairCoverageAt_of_checked 39 43 (by decide) coverage_row1876

theorem checked_row1877 :
    checkIntSupportedRow integerGrams directData pair1877 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1877.xor, columns_query138, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1877_0018
  · exact coefficient_1877_0085
  · exact coefficient_1877_0147
  · exact coefficient_1877_0212
  · exact coefficient_1877_0401
  · exact coefficient_1877_0636
  · exact coefficient_1877_0855
  · exact coefficient_1877_1297
  · exact coefficient_1877_1341
  · exact coefficient_1877_1380
  · exact coefficient_1877_1422
  · exact coefficient_1877_1877
  · exact coefficient_1877_2112
  · exact coefficient_1877_2247

theorem coverage_row1877 :
    checkPairCoverage directData pair1877 = true := by
  apply row_coverage_of_columns directData pair1877 columns138
    (by rw [pair_query1877.xor, columns_query138])
    ⟨11, by decide⟩
  exact pair_query1877.decode

theorem row_a039_c044 : integerRowAt 39 44 = true := by
  exact integerRowAt_of_checked 39 44 (by decide) checked_row1877

theorem coverage_a039_c044 : pairCoverageAt 39 44 = true := by
  exact pairCoverageAt_of_checked 39 44 (by decide) coverage_row1877

theorem checked_row1878 :
    checkIntSupportedRow integerGrams directData pair1878 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1878.xor, columns_query170, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1878_0025
  · exact coefficient_1878_0092
  · exact coefficient_1878_0154
  · exact coefficient_1878_0219
  · exact coefficient_1878_0408
  · exact coefficient_1878_0643
  · exact coefficient_1878_0862
  · exact coefficient_1878_0968
  · exact coefficient_1878_1019
  · exact coefficient_1878_1065
  · exact coefficient_1878_1114
  · exact coefficient_1878_1878
  · exact coefficient_1878_2113
  · exact coefficient_1878_2248

theorem coverage_row1878 :
    checkPairCoverage directData pair1878 = true := by
  apply row_coverage_of_columns directData pair1878 columns170
    (by rw [pair_query1878.xor, columns_query170])
    ⟨11, by decide⟩
  exact pair_query1878.decode

theorem row_a039_c045 : integerRowAt 39 45 = true := by
  exact integerRowAt_of_checked 39 45 (by decide) checked_row1878

theorem coverage_a039_c045 : pairCoverageAt 39 45 = true := by
  exact pairCoverageAt_of_checked 39 45 (by decide) coverage_row1878

theorem checked_row1879 :
    checkIntSupportedRow integerGrams directData pair1879 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1879.xor, columns_query168, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1879_0032
  · exact coefficient_1879_0099
  · exact coefficient_1879_0161
  · exact coefficient_1879_0226
  · exact coefficient_1879_0415
  · exact coefficient_1879_0650
  · exact coefficient_1879_0869
  · exact coefficient_1879_0961
  · exact coefficient_1879_1012
  · exact coefficient_1879_1058
  · exact coefficient_1879_1107
  · exact coefficient_1879_1879
  · exact coefficient_1879_2114
  · exact coefficient_1879_2249

theorem coverage_row1879 :
    checkPairCoverage directData pair1879 = true := by
  apply row_coverage_of_columns directData pair1879 columns168
    (by rw [pair_query1879.xor, columns_query168])
    ⟨11, by decide⟩
  exact pair_query1879.decode

theorem row_a039_c046 : integerRowAt 39 46 = true := by
  exact integerRowAt_of_checked 39 46 (by decide) checked_row1879

theorem coverage_a039_c046 : pairCoverageAt 39 46 = true := by
  exact pairCoverageAt_of_checked 39 46 (by decide) coverage_row1879

theorem checked_row1880 :
    checkIntSupportedRow integerGrams directData pair1880 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1880.xor, columns_query152, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1880_0059
  · exact coefficient_1880_0126
  · exact coefficient_1880_0188
  · exact coefficient_1880_0253
  · exact coefficient_1880_0442
  · exact coefficient_1880_0677
  · exact coefficient_1880_0896
  · exact coefficient_1880_1099
  · exact coefficient_1880_1415
  · exact coefficient_1880_1682
  · exact coefficient_1880_1825
  · exact coefficient_1880_1855
  · exact coefficient_1880_1880
  · exact coefficient_1880_1908

theorem coverage_row1880 :
    checkPairCoverage directData pair1880 = true := by
  apply row_coverage_of_columns directData pair1880 columns152
    (by rw [pair_query1880.xor, columns_query152])
    ⟨12, by decide⟩
  exact pair_query1880.decode

theorem row_a039_c047 : integerRowAt 39 47 = true := by
  exact integerRowAt_of_checked 39 47 (by decide) checked_row1880

theorem coverage_a039_c047 : pairCoverageAt 39 47 = true := by
  exact pairCoverageAt_of_checked 39 47 (by decide) coverage_row1880

theorem checked_row1881 :
    checkIntSupportedRow integerGrams directData pair1881 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1881.xor, columns_query144, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1881_0060
  · exact coefficient_1881_0125
  · exact coefficient_1881_0189
  · exact coefficient_1881_0252
  · exact coefficient_1881_0502
  · exact coefficient_1881_0733
  · exact coefficient_1881_0948
  · exact coefficient_1881_1147
  · exact coefficient_1881_1456
  · exact coefficient_1881_1716
  · exact coefficient_1881_1826
  · exact coefficient_1881_1854
  · exact coefficient_1881_1881
  · exact coefficient_1881_1907

theorem coverage_row1881 :
    checkPairCoverage directData pair1881 = true := by
  apply row_coverage_of_columns directData pair1881 columns144
    (by rw [pair_query1881.xor, columns_query144])
    ⟨12, by decide⟩
  exact pair_query1881.decode

theorem row_a039_c048 : integerRowAt 39 48 = true := by
  exact integerRowAt_of_checked 39 48 (by decide) checked_row1881

theorem coverage_a039_c048 : pairCoverageAt 39 48 = true := by
  exact pairCoverageAt_of_checked 39 48 (by decide) coverage_row1881

theorem checked_row1882 :
    checkIntSupportedRow integerGrams directData pair1882 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1882.xor, columns_query016, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1882_0057
  · exact coefficient_1882_0124
  · exact coefficient_1882_0190
  · exact coefficient_1882_0255
  · exact coefficient_1882_0319
  · exact coefficient_1882_0562
  · exact coefficient_1882_0789
  · exact coefficient_1882_1000
  · exact coefficient_1882_1330
  · exact coefficient_1882_1611
  · exact coefficient_1882_1823
  · exact coefficient_1882_1853
  · exact coefficient_1882_1882
  · exact coefficient_1882_1910
  · exact coefficient_1882_1937
  · exact coefficient_1882_1963
  · exact coefficient_1882_1988
  · exact coefficient_1882_2012
  · exact coefficient_1882_2035
  · exact coefficient_1882_2057

theorem coverage_row1882 :
    checkPairCoverage directData pair1882 = true := by
  apply row_coverage_of_columns directData pair1882 columns016
    (by rw [pair_query1882.xor, columns_query016])
    ⟨12, by decide⟩
  exact pair_query1882.decode

theorem row_a039_c049 : integerRowAt 39 49 = true := by
  exact integerRowAt_of_checked 39 49 (by decide) checked_row1882

theorem coverage_a039_c049 : pairCoverageAt 39 49 = true := by
  exact pairCoverageAt_of_checked 39 49 (by decide) coverage_row1882

theorem checked_row1883 :
    checkIntSupportedRow integerGrams directData pair1883 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1883.xor, columns_query024, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1883_0058
  · exact coefficient_1883_0123
  · exact coefficient_1883_0191
  · exact coefficient_1883_0254
  · exact coefficient_1883_0381
  · exact coefficient_1883_0620
  · exact coefficient_1883_0843
  · exact coefficient_1883_1050
  · exact coefficient_1883_1373
  · exact coefficient_1883_1647
  · exact coefficient_1883_1824
  · exact coefficient_1883_1852
  · exact coefficient_1883_1883
  · exact coefficient_1883_1909

theorem coverage_row1883 :
    checkPairCoverage directData pair1883 = true := by
  apply row_coverage_of_columns directData pair1883 columns024
    (by rw [pair_query1883.xor, columns_query024])
    ⟨12, by decide⟩
  exact pair_query1883.decode

theorem row_a039_c050 : integerRowAt 39 50 = true := by
  exact integerRowAt_of_checked 39 50 (by decide) checked_row1883

theorem coverage_a039_c050 : pairCoverageAt 39 50 = true := by
  exact pairCoverageAt_of_checked 39 50 (by decide) coverage_row1883

theorem checked_row1884 :
    checkIntSupportedRow integerGrams directData pair1884 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1884.xor, columns_query156, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1884_0192
  · exact coefficient_1884_0317
  · exact coefficient_1884_0380
  · exact coefficient_1884_0438
  · exact coefficient_1884_0499
  · exact coefficient_1884_0678
  · exact coefficient_1884_0895
  · exact coefficient_1884_1884
  · exact coefficient_1884_1935

theorem coverage_row1884 :
    checkPairCoverage directData pair1884 = true := by
  apply row_coverage_of_columns directData pair1884 columns156
    (by rw [pair_query1884.xor, columns_query156])
    ⟨7, by decide⟩
  exact pair_query1884.decode

theorem row_a039_c051 : integerRowAt 39 51 = true := by
  exact integerRowAt_of_checked 39 51 (by decide) checked_row1884

theorem coverage_a039_c051 : pairCoverageAt 39 51 = true := by
  exact pairCoverageAt_of_checked 39 51 (by decide) coverage_row1884

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
