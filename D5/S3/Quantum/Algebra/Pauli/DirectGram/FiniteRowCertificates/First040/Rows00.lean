/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/Rows00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a040_c040 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/Rows00.row_a040_c040
   digest: Exact row_a040_c040 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Columns31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1900 :
    checkIntSupportedRow integerGrams directData pair1900 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1900.xor, columns_query000, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1900_0000
  · exact coefficient_1900_0067
  · exact coefficient_1900_0133
  · exact coefficient_1900_0198
  · exact coefficient_1900_0262
  · exact coefficient_1900_0325
  · exact coefficient_1900_0387
  · exact coefficient_1900_0448
  · exact coefficient_1900_0508
  · exact coefficient_1900_0567
  · exact coefficient_1900_0625
  · exact coefficient_1900_0682
  · exact coefficient_1900_0738
  · exact coefficient_1900_0793
  · exact coefficient_1900_0847
  · exact coefficient_1900_0900
  · exact coefficient_1900_0952
  · exact coefficient_1900_1003
  · exact coefficient_1900_1053
  · exact coefficient_1900_1102
  · exact coefficient_1900_1150
  · exact coefficient_1900_1197
  · exact coefficient_1900_1243
  · exact coefficient_1900_1288
  · exact coefficient_1900_1332
  · exact coefficient_1900_1375
  · exact coefficient_1900_1417
  · exact coefficient_1900_1458
  · exact coefficient_1900_1498
  · exact coefficient_1900_1537
  · exact coefficient_1900_1575
  · exact coefficient_1900_1612
  · exact coefficient_1900_1648
  · exact coefficient_1900_1683
  · exact coefficient_1900_1717
  · exact coefficient_1900_1750
  · exact coefficient_1900_1782
  · exact coefficient_1900_1813
  · exact coefficient_1900_1843
  · exact coefficient_1900_1872
  · exact coefficient_1900_1900
  · exact coefficient_1900_1927
  · exact coefficient_1900_1953
  · exact coefficient_1900_1978
  · exact coefficient_1900_2002
  · exact coefficient_1900_2025
  · exact coefficient_1900_2047
  · exact coefficient_1900_2068
  · exact coefficient_1900_2088
  · exact coefficient_1900_2107
  · exact coefficient_1900_2125
  · exact coefficient_1900_2142
  · exact coefficient_1900_2158
  · exact coefficient_1900_2173
  · exact coefficient_1900_2187
  · exact coefficient_1900_2200
  · exact coefficient_1900_2212
  · exact coefficient_1900_2223
  · exact coefficient_1900_2233
  · exact coefficient_1900_2242
  · exact coefficient_1900_2250
  · exact coefficient_1900_2257
  · exact coefficient_1900_2263
  · exact coefficient_1900_2268
  · exact coefficient_1900_2272
  · exact coefficient_1900_2275
  · exact coefficient_1900_2277

theorem coverage_row1900 :
    checkPairCoverage directData pair1900 = true := by
  apply row_coverage_of_columns directData pair1900 columns000
    (by rw [pair_query1900.xor, columns_query000])
    ⟨40, by decide⟩
  exact pair_query1900.decode

theorem row_a040_c040 : integerRowAt 40 40 = true := by
  exact integerRowAt_of_checked 40 40 (by decide) checked_row1900

theorem coverage_a040_c040 : pairCoverageAt 40 40 = true := by
  exact pairCoverageAt_of_checked 40 40 (by decide) coverage_row1900

theorem checked_row1901 :
    checkIntSupportedRow integerGrams directData pair1901 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1901.xor, columns_query132, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1901_0007
  · exact coefficient_1901_0072
  · exact coefficient_1901_0136
  · exact coefficient_1901_0199
  · exact coefficient_1901_0515
  · exact coefficient_1901_0572
  · exact coefficient_1901_0628
  · exact coefficient_1901_0683
  · exact coefficient_1901_1103
  · exact coefficient_1901_1418
  · exact coefficient_1901_1684
  · exact coefficient_1901_1901
  · exact coefficient_1901_2126
  · exact coefficient_1901_2251

theorem coverage_row1901 :
    checkPairCoverage directData pair1901 = true := by
  apply row_coverage_of_columns directData pair1901 columns132
    (by rw [pair_query1901.xor, columns_query132])
    ⟨11, by decide⟩
  exact pair_query1901.decode

theorem row_a040_c041 : integerRowAt 40 41 = true := by
  exact integerRowAt_of_checked 40 41 (by decide) checked_row1901

theorem coverage_a040_c041 : pairCoverageAt 40 41 = true := by
  exact pairCoverageAt_of_checked 40 41 (by decide) coverage_row1901

theorem checked_row1902 :
    checkIntSupportedRow integerGrams directData pair1902 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1902.xor, columns_query196, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1902_0011
  · exact coefficient_1902_0076
  · exact coefficient_1902_0140
  · exact coefficient_1902_0203
  · exact coefficient_1902_0273
  · exact coefficient_1902_0334
  · exact coefficient_1902_0394
  · exact coefficient_1902_0453
  · exact coefficient_1902_1104
  · exact coefficient_1902_1419
  · exact coefficient_1902_1685
  · exact coefficient_1902_1902
  · exact coefficient_1902_2127
  · exact coefficient_1902_2252

theorem coverage_row1902 :
    checkPairCoverage directData pair1902 = true := by
  apply row_coverage_of_columns directData pair1902 columns196
    (by rw [pair_query1902.xor, columns_query196])
    ⟨11, by decide⟩
  exact pair_query1902.decode

theorem row_a040_c042 : integerRowAt 40 42 = true := by
  exact integerRowAt_of_checked 40 42 (by decide) checked_row1902

theorem coverage_a040_c042 : pairCoverageAt 40 42 = true := by
  exact pairCoverageAt_of_checked 40 42 (by decide) coverage_row1902

theorem checked_row1903 :
    checkIntSupportedRow integerGrams directData pair1903 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1903.xor, columns_query192, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1903_0015
  · exact coefficient_1903_0080
  · exact coefficient_1903_0144
  · exact coefficient_1903_0207
  · exact coefficient_1903_0269
  · exact coefficient_1903_0330
  · exact coefficient_1903_0390
  · exact coefficient_1903_0449
  · exact coefficient_1903_1105
  · exact coefficient_1903_1420
  · exact coefficient_1903_1686
  · exact coefficient_1903_1903
  · exact coefficient_1903_2128
  · exact coefficient_1903_2253

theorem coverage_row1903 :
    checkPairCoverage directData pair1903 = true := by
  apply row_coverage_of_columns directData pair1903 columns192
    (by rw [pair_query1903.xor, columns_query192])
    ⟨11, by decide⟩
  exact pair_query1903.decode

theorem row_a040_c043 : integerRowAt 40 43 = true := by
  exact integerRowAt_of_checked 40 43 (by decide) checked_row1903

theorem coverage_a040_c043 : pairCoverageAt 40 43 = true := by
  exact pairCoverageAt_of_checked 40 43 (by decide) coverage_row1903

theorem checked_row1904 :
    checkIntSupportedRow integerGrams directData pair1904 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1904.xor, columns_query130, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1904_0019
  · exact coefficient_1904_0084
  · exact coefficient_1904_0148
  · exact coefficient_1904_0211
  · exact coefficient_1904_0461
  · exact coefficient_1904_0692
  · exact coefficient_1904_0907
  · exact coefficient_1904_1298
  · exact coefficient_1904_1340
  · exact coefficient_1904_1381
  · exact coefficient_1904_1421
  · exact coefficient_1904_1904
  · exact coefficient_1904_2129
  · exact coefficient_1904_2254

theorem coverage_row1904 :
    checkPairCoverage directData pair1904 = true := by
  apply row_coverage_of_columns directData pair1904 columns130
    (by rw [pair_query1904.xor, columns_query130])
    ⟨11, by decide⟩
  exact pair_query1904.decode

theorem row_a040_c044 : integerRowAt 40 44 = true := by
  exact integerRowAt_of_checked 40 44 (by decide) checked_row1904

theorem coverage_a040_c044 : pairCoverageAt 40 44 = true := by
  exact pairCoverageAt_of_checked 40 44 (by decide) coverage_row1904

theorem checked_row1905 :
    checkIntSupportedRow integerGrams directData pair1905 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1905.xor, columns_query162, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1905_0026
  · exact coefficient_1905_0091
  · exact coefficient_1905_0155
  · exact coefficient_1905_0218
  · exact coefficient_1905_0468
  · exact coefficient_1905_0699
  · exact coefficient_1905_0914
  · exact coefficient_1905_0969
  · exact coefficient_1905_1018
  · exact coefficient_1905_1066
  · exact coefficient_1905_1113
  · exact coefficient_1905_1905
  · exact coefficient_1905_2130
  · exact coefficient_1905_2255

theorem coverage_row1905 :
    checkPairCoverage directData pair1905 = true := by
  apply row_coverage_of_columns directData pair1905 columns162
    (by rw [pair_query1905.xor, columns_query162])
    ⟨11, by decide⟩
  exact pair_query1905.decode

theorem row_a040_c045 : integerRowAt 40 45 = true := by
  exact integerRowAt_of_checked 40 45 (by decide) checked_row1905

theorem coverage_a040_c045 : pairCoverageAt 40 45 = true := by
  exact pairCoverageAt_of_checked 40 45 (by decide) coverage_row1905

theorem checked_row1906 :
    checkIntSupportedRow integerGrams directData pair1906 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1906.xor, columns_query160, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1906_0033
  · exact coefficient_1906_0098
  · exact coefficient_1906_0162
  · exact coefficient_1906_0225
  · exact coefficient_1906_0475
  · exact coefficient_1906_0706
  · exact coefficient_1906_0921
  · exact coefficient_1906_0962
  · exact coefficient_1906_1011
  · exact coefficient_1906_1059
  · exact coefficient_1906_1106
  · exact coefficient_1906_1906
  · exact coefficient_1906_2131
  · exact coefficient_1906_2256

theorem coverage_row1906 :
    checkPairCoverage directData pair1906 = true := by
  apply row_coverage_of_columns directData pair1906 columns160
    (by rw [pair_query1906.xor, columns_query160])
    ⟨11, by decide⟩
  exact pair_query1906.decode

theorem row_a040_c046 : integerRowAt 40 46 = true := by
  exact integerRowAt_of_checked 40 46 (by decide) checked_row1906

theorem coverage_a040_c046 : pairCoverageAt 40 46 = true := by
  exact pairCoverageAt_of_checked 40 46 (by decide) coverage_row1906

theorem checked_row1907 :
    checkIntSupportedRow integerGrams directData pair1907 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1907.xor, columns_query144, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1907_0060
  · exact coefficient_1907_0125
  · exact coefficient_1907_0189
  · exact coefficient_1907_0252
  · exact coefficient_1907_0502
  · exact coefficient_1907_0733
  · exact coefficient_1907_0948
  · exact coefficient_1907_1147
  · exact coefficient_1907_1456
  · exact coefficient_1907_1716
  · exact coefficient_1907_1826
  · exact coefficient_1907_1854
  · exact coefficient_1907_1881
  · exact coefficient_1907_1907

theorem coverage_row1907 :
    checkPairCoverage directData pair1907 = true := by
  apply row_coverage_of_columns directData pair1907 columns144
    (by rw [pair_query1907.xor, columns_query144])
    ⟨13, by decide⟩
  exact pair_query1907.decode

theorem row_a040_c047 : integerRowAt 40 47 = true := by
  exact integerRowAt_of_checked 40 47 (by decide) checked_row1907

theorem coverage_a040_c047 : pairCoverageAt 40 47 = true := by
  exact pairCoverageAt_of_checked 40 47 (by decide) coverage_row1907

theorem checked_row1908 :
    checkIntSupportedRow integerGrams directData pair1908 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1908.xor, columns_query152, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1908_0059
  · exact coefficient_1908_0126
  · exact coefficient_1908_0188
  · exact coefficient_1908_0253
  · exact coefficient_1908_0442
  · exact coefficient_1908_0677
  · exact coefficient_1908_0896
  · exact coefficient_1908_1099
  · exact coefficient_1908_1415
  · exact coefficient_1908_1682
  · exact coefficient_1908_1825
  · exact coefficient_1908_1855
  · exact coefficient_1908_1880
  · exact coefficient_1908_1908

theorem coverage_row1908 :
    checkPairCoverage directData pair1908 = true := by
  apply row_coverage_of_columns directData pair1908 columns152
    (by rw [pair_query1908.xor, columns_query152])
    ⟨13, by decide⟩
  exact pair_query1908.decode

theorem row_a040_c048 : integerRowAt 40 48 = true := by
  exact integerRowAt_of_checked 40 48 (by decide) checked_row1908

theorem coverage_a040_c048 : pairCoverageAt 40 48 = true := by
  exact pairCoverageAt_of_checked 40 48 (by decide) coverage_row1908

theorem checked_row1909 :
    checkIntSupportedRow integerGrams directData pair1909 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1909.xor, columns_query024, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1909_0058
  · exact coefficient_1909_0123
  · exact coefficient_1909_0191
  · exact coefficient_1909_0254
  · exact coefficient_1909_0381
  · exact coefficient_1909_0620
  · exact coefficient_1909_0843
  · exact coefficient_1909_1050
  · exact coefficient_1909_1373
  · exact coefficient_1909_1647
  · exact coefficient_1909_1824
  · exact coefficient_1909_1852
  · exact coefficient_1909_1883
  · exact coefficient_1909_1909

theorem coverage_row1909 :
    checkPairCoverage directData pair1909 = true := by
  apply row_coverage_of_columns directData pair1909 columns024
    (by rw [pair_query1909.xor, columns_query024])
    ⟨13, by decide⟩
  exact pair_query1909.decode

theorem row_a040_c049 : integerRowAt 40 49 = true := by
  exact integerRowAt_of_checked 40 49 (by decide) checked_row1909

theorem coverage_a040_c049 : pairCoverageAt 40 49 = true := by
  exact pairCoverageAt_of_checked 40 49 (by decide) coverage_row1909

theorem checked_row1910 :
    checkIntSupportedRow integerGrams directData pair1910 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1910.xor, columns_query016, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1910_0057
  · exact coefficient_1910_0124
  · exact coefficient_1910_0190
  · exact coefficient_1910_0255
  · exact coefficient_1910_0319
  · exact coefficient_1910_0562
  · exact coefficient_1910_0789
  · exact coefficient_1910_1000
  · exact coefficient_1910_1330
  · exact coefficient_1910_1611
  · exact coefficient_1910_1823
  · exact coefficient_1910_1853
  · exact coefficient_1910_1882
  · exact coefficient_1910_1910
  · exact coefficient_1910_1937
  · exact coefficient_1910_1963
  · exact coefficient_1910_1988
  · exact coefficient_1910_2012
  · exact coefficient_1910_2035
  · exact coefficient_1910_2057

theorem coverage_row1910 :
    checkPairCoverage directData pair1910 = true := by
  apply row_coverage_of_columns directData pair1910 columns016
    (by rw [pair_query1910.xor, columns_query016])
    ⟨13, by decide⟩
  exact pair_query1910.decode

theorem row_a040_c050 : integerRowAt 40 50 = true := by
  exact integerRowAt_of_checked 40 50 (by decide) checked_row1910

theorem coverage_a040_c050 : pairCoverageAt 40 50 = true := by
  exact pairCoverageAt_of_checked 40 50 (by decide) coverage_row1910

theorem checked_row1911 :
    checkIntSupportedRow integerGrams directData pair1911 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1911.xor, columns_query148, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1911_0256
  · exact coefficient_1911_0318
  · exact coefficient_1911_0379
  · exact coefficient_1911_0439
  · exact coefficient_1911_0498
  · exact coefficient_1911_0734
  · exact coefficient_1911_0947
  · exact coefficient_1911_1911
  · exact coefficient_1911_1936

theorem coverage_row1911 :
    checkPairCoverage directData pair1911 = true := by
  apply row_coverage_of_columns directData pair1911 columns148
    (by rw [pair_query1911.xor, columns_query148])
    ⟨7, by decide⟩
  exact pair_query1911.decode

theorem row_a040_c051 : integerRowAt 40 51 = true := by
  exact integerRowAt_of_checked 40 51 (by decide) checked_row1911

theorem coverage_a040_c051 : pairCoverageAt 40 51 = true := by
  exact pairCoverageAt_of_checked 40 51 (by decide) coverage_row1911

theorem checked_row1912 :
    checkIntSupportedRow integerGrams directData pair1912 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1912.xor, columns_query212, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1912_0257
  · exact coefficient_1912_0504
  · exact coefficient_1912_0560
  · exact coefficient_1912_0617
  · exact coefficient_1912_0673
  · exact coefficient_1912_0728
  · exact coefficient_1912_0946
  · exact coefficient_1912_1912
  · exact coefficient_1912_1961

theorem coverage_row1912 :
    checkPairCoverage directData pair1912 = true := by
  apply row_coverage_of_columns directData pair1912 columns212
    (by rw [pair_query1912.xor, columns_query212])
    ⟨7, by decide⟩
  exact pair_query1912.decode

theorem row_a040_c052 : integerRowAt 40 52 = true := by
  exact integerRowAt_of_checked 40 52 (by decide) checked_row1912

theorem coverage_a040_c052 : pairCoverageAt 40 52 = true := by
  exact pairCoverageAt_of_checked 40 52 (by decide) coverage_row1912

theorem checked_row1913 :
    checkIntSupportedRow integerGrams directData pair1913 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1913.xor, columns_query208, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1913_0258
  · exact coefficient_1913_0503
  · exact coefficient_1913_0732
  · exact coefficient_1913_0786
  · exact coefficient_1913_0839
  · exact coefficient_1913_0891
  · exact coefficient_1913_0942
  · exact coefficient_1913_1913
  · exact coefficient_1913_1985

theorem coverage_row1913 :
    checkPairCoverage directData pair1913 = true := by
  apply row_coverage_of_columns directData pair1913 columns208
    (by rw [pair_query1913.xor, columns_query208])
    ⟨7, by decide⟩
  exact pair_query1913.decode

theorem row_a040_c053 : integerRowAt 40 53 = true := by
  exact integerRowAt_of_checked 40 53 (by decide) checked_row1913

theorem coverage_a040_c053 : pairCoverageAt 40 53 = true := by
  exact pairCoverageAt_of_checked 40 53 (by decide) coverage_row1913

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
