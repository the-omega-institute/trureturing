/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a039_c052 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/Rows01.row_a039_c052
   digest: Exact row_a039_c052 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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

theorem checked_row1885 :
    checkIntSupportedRow integerGrams directData pair1885 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1885.xor, columns_query220, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1885_0193
  · exact coefficient_1885_0444
  · exact coefficient_1885_0559
  · exact coefficient_1885_0618
  · exact coefficient_1885_0672
  · exact coefficient_1885_0729
  · exact coefficient_1885_0894
  · exact coefficient_1885_1885
  · exact coefficient_1885_1960

theorem coverage_row1885 :
    checkPairCoverage directData pair1885 = true := by
  apply row_coverage_of_columns directData pair1885 columns220
    (by rw [pair_query1885.xor, columns_query220])
    ⟨7, by decide⟩
  exact pair_query1885.decode

theorem row_a039_c052 : integerRowAt 39 52 = true := by
  exact integerRowAt_of_checked 39 52 (by decide) checked_row1885

theorem coverage_a039_c052 : pairCoverageAt 39 52 = true := by
  exact pairCoverageAt_of_checked 39 52 (by decide) coverage_row1885

theorem checked_row1886 :
    checkIntSupportedRow integerGrams directData pair1886 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1886.xor, columns_query216, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1886_0194
  · exact coefficient_1886_0443
  · exact coefficient_1886_0676
  · exact coefficient_1886_0785
  · exact coefficient_1886_0840
  · exact coefficient_1886_0890
  · exact coefficient_1886_0943
  · exact coefficient_1886_1886
  · exact coefficient_1886_1984

theorem coverage_row1886 :
    checkPairCoverage directData pair1886 = true := by
  apply row_coverage_of_columns directData pair1886 columns216
    (by rw [pair_query1886.xor, columns_query216])
    ⟨7, by decide⟩
  exact pair_query1886.decode

theorem row_a039_c053 : integerRowAt 39 53 = true := by
  exact integerRowAt_of_checked 39 53 (by decide) checked_row1886

theorem coverage_a039_c053 : pairCoverageAt 39 53 = true := by
  exact pairCoverageAt_of_checked 39 53 (by decide) coverage_row1886

theorem checked_row1887 :
    checkIntSupportedRow integerGrams directData pair1887 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1887.xor, columns_query154, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1887_0195
  · exact coefficient_1887_0995
  · exact coefficient_1887_1046
  · exact coefficient_1887_1092
  · exact coefficient_1887_1141
  · exact coefficient_1887_1416
  · exact coefficient_1887_1681
  · exact coefficient_1887_1887
  · exact coefficient_1887_2007

theorem coverage_row1887 :
    checkPairCoverage directData pair1887 = true := by
  apply row_coverage_of_columns directData pair1887 columns154
    (by rw [pair_query1887.xor, columns_query154])
    ⟨7, by decide⟩
  exact pair_query1887.decode

theorem row_a039_c054 : integerRowAt 39 54 = true := by
  exact integerRowAt_of_checked 39 54 (by decide) checked_row1887

theorem coverage_a039_c054 : pairCoverageAt 39 54 = true := by
  exact pairCoverageAt_of_checked 39 54 (by decide) coverage_row1887

theorem checked_row1888 :
    checkIntSupportedRow integerGrams directData pair1888 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1888.xor, columns_query186, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1888_0196
  · exact coefficient_1888_1101
  · exact coefficient_1888_1324
  · exact coefficient_1888_1368
  · exact coefficient_1888_1407
  · exact coefficient_1888_1449
  · exact coefficient_1888_1680
  · exact coefficient_1888_1888
  · exact coefficient_1888_2029

theorem coverage_row1888 :
    checkPairCoverage directData pair1888 = true := by
  apply row_coverage_of_columns directData pair1888 columns186
    (by rw [pair_query1888.xor, columns_query186])
    ⟨7, by decide⟩
  exact pair_query1888.decode

theorem row_a039_c055 : integerRowAt 39 55 = true := by
  exact integerRowAt_of_checked 39 55 (by decide) checked_row1888

theorem coverage_a039_c055 : pairCoverageAt 39 55 = true := by
  exact pairCoverageAt_of_checked 39 55 (by decide) coverage_row1888

theorem checked_row1889 :
    checkIntSupportedRow integerGrams directData pair1889 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1889.xor, columns_query184, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1889_0197
  · exact coefficient_1889_1100
  · exact coefficient_1889_1414
  · exact coefficient_1889_1604
  · exact coefficient_1889_1641
  · exact coefficient_1889_1673
  · exact coefficient_1889_1708
  · exact coefficient_1889_1889
  · exact coefficient_1889_2050

theorem coverage_row1889 :
    checkPairCoverage directData pair1889 = true := by
  apply row_coverage_of_columns directData pair1889 columns184
    (by rw [pair_query1889.xor, columns_query184])
    ⟨7, by decide⟩
  exact pair_query1889.decode

theorem row_a039_c056 : integerRowAt 39 56 = true := by
  exact integerRowAt_of_checked 39 56 (by decide) checked_row1889

theorem coverage_a039_c056 : pairCoverageAt 39 56 = true := by
  exact pairCoverageAt_of_checked 39 56 (by decide) coverage_row1889

theorem checked_row1890 :
    checkIntSupportedRow integerGrams directData pair1890 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1890.xor, columns_query153, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1890_0049
  · exact coefficient_1890_0116
  · exact coefficient_1890_0178
  · exact coefficient_1890_0243
  · exact coefficient_1890_0432
  · exact coefficient_1890_0667
  · exact coefficient_1890_0886
  · exact coefficient_1890_1089
  · exact coefficient_1890_1405
  · exact coefficient_1890_1672
  · exact coefficient_1890_1835
  · exact coefficient_1890_1865
  · exact coefficient_1890_1890
  · exact coefficient_1890_1918

theorem coverage_row1890 :
    checkPairCoverage directData pair1890 = true := by
  apply row_coverage_of_columns directData pair1890 columns153
    (by rw [pair_query1890.xor, columns_query153])
    ⟨12, by decide⟩
  exact pair_query1890.decode

theorem row_a039_c057 : integerRowAt 39 57 = true := by
  exact integerRowAt_of_checked 39 57 (by decide) checked_row1890

theorem coverage_a039_c057 : pairCoverageAt 39 57 = true := by
  exact pairCoverageAt_of_checked 39 57 (by decide) coverage_row1890

theorem checked_row1891 :
    checkIntSupportedRow integerGrams directData pair1891 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1891.xor, columns_query145, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1891_0050
  · exact coefficient_1891_0115
  · exact coefficient_1891_0179
  · exact coefficient_1891_0242
  · exact coefficient_1891_0492
  · exact coefficient_1891_0723
  · exact coefficient_1891_0938
  · exact coefficient_1891_1137
  · exact coefficient_1891_1446
  · exact coefficient_1891_1706
  · exact coefficient_1891_1836
  · exact coefficient_1891_1864
  · exact coefficient_1891_1891
  · exact coefficient_1891_1917

theorem coverage_row1891 :
    checkPairCoverage directData pair1891 = true := by
  apply row_coverage_of_columns directData pair1891 columns145
    (by rw [pair_query1891.xor, columns_query145])
    ⟨12, by decide⟩
  exact pair_query1891.decode

theorem row_a039_c058 : integerRowAt 39 58 = true := by
  exact integerRowAt_of_checked 39 58 (by decide) checked_row1891

theorem coverage_a039_c058 : pairCoverageAt 39 58 = true := by
  exact pairCoverageAt_of_checked 39 58 (by decide) coverage_row1891

theorem checked_row1892 :
    checkIntSupportedRow integerGrams directData pair1892 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1892.xor, columns_query017, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1892_0047
  · exact coefficient_1892_0114
  · exact coefficient_1892_0180
  · exact coefficient_1892_0245
  · exact coefficient_1892_0309
  · exact coefficient_1892_0552
  · exact coefficient_1892_0779
  · exact coefficient_1892_0990
  · exact coefficient_1892_1320
  · exact coefficient_1892_1601
  · exact coefficient_1892_1833
  · exact coefficient_1892_1863
  · exact coefficient_1892_1892
  · exact coefficient_1892_1920
  · exact coefficient_1892_1947
  · exact coefficient_1892_1973
  · exact coefficient_1892_1998
  · exact coefficient_1892_2022
  · exact coefficient_1892_2045
  · exact coefficient_1892_2067

theorem coverage_row1892 :
    checkPairCoverage directData pair1892 = true := by
  apply row_coverage_of_columns directData pair1892 columns017
    (by rw [pair_query1892.xor, columns_query017])
    ⟨12, by decide⟩
  exact pair_query1892.decode

theorem row_a039_c059 : integerRowAt 39 59 = true := by
  exact integerRowAt_of_checked 39 59 (by decide) checked_row1892

theorem coverage_a039_c059 : pairCoverageAt 39 59 = true := by
  exact pairCoverageAt_of_checked 39 59 (by decide) coverage_row1892

theorem checked_row1893 :
    checkIntSupportedRow integerGrams directData pair1893 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1893.xor, columns_query025, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1893_0048
  · exact coefficient_1893_0113
  · exact coefficient_1893_0181
  · exact coefficient_1893_0244
  · exact coefficient_1893_0371
  · exact coefficient_1893_0610
  · exact coefficient_1893_0833
  · exact coefficient_1893_1040
  · exact coefficient_1893_1363
  · exact coefficient_1893_1637
  · exact coefficient_1893_1834
  · exact coefficient_1893_1862
  · exact coefficient_1893_1893
  · exact coefficient_1893_1919

theorem coverage_row1893 :
    checkPairCoverage directData pair1893 = true := by
  apply row_coverage_of_columns directData pair1893 columns025
    (by rw [pair_query1893.xor, columns_query025])
    ⟨12, by decide⟩
  exact pair_query1893.decode

theorem row_a039_c060 : integerRowAt 39 60 = true := by
  exact integerRowAt_of_checked 39 60 (by decide) checked_row1893

theorem coverage_a039_c060 : pairCoverageAt 39 60 = true := by
  exact pairCoverageAt_of_checked 39 60 (by decide) coverage_row1893

theorem checked_row1894 :
    checkIntSupportedRow integerGrams directData pair1894 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1894.xor, columns_query157, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1894_0182
  · exact coefficient_1894_0307
  · exact coefficient_1894_0370
  · exact coefficient_1894_0428
  · exact coefficient_1894_0489
  · exact coefficient_1894_0668
  · exact coefficient_1894_0885
  · exact coefficient_1894_1894
  · exact coefficient_1894_1945

theorem coverage_row1894 :
    checkPairCoverage directData pair1894 = true := by
  apply row_coverage_of_columns directData pair1894 columns157
    (by rw [pair_query1894.xor, columns_query157])
    ⟨7, by decide⟩
  exact pair_query1894.decode

theorem row_a039_c061 : integerRowAt 39 61 = true := by
  exact integerRowAt_of_checked 39 61 (by decide) checked_row1894

theorem coverage_a039_c061 : pairCoverageAt 39 61 = true := by
  exact pairCoverageAt_of_checked 39 61 (by decide) coverage_row1894

theorem checked_row1895 :
    checkIntSupportedRow integerGrams directData pair1895 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1895.xor, columns_query221, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1895_0183
  · exact coefficient_1895_0434
  · exact coefficient_1895_0549
  · exact coefficient_1895_0608
  · exact coefficient_1895_0662
  · exact coefficient_1895_0719
  · exact coefficient_1895_0884
  · exact coefficient_1895_1895
  · exact coefficient_1895_1970

theorem coverage_row1895 :
    checkPairCoverage directData pair1895 = true := by
  apply row_coverage_of_columns directData pair1895 columns221
    (by rw [pair_query1895.xor, columns_query221])
    ⟨7, by decide⟩
  exact pair_query1895.decode

theorem row_a039_c062 : integerRowAt 39 62 = true := by
  exact integerRowAt_of_checked 39 62 (by decide) checked_row1895

theorem coverage_a039_c062 : pairCoverageAt 39 62 = true := by
  exact pairCoverageAt_of_checked 39 62 (by decide) coverage_row1895

theorem checked_row1896 :
    checkIntSupportedRow integerGrams directData pair1896 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1896.xor, columns_query217, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1896_0184
  · exact coefficient_1896_0433
  · exact coefficient_1896_0666
  · exact coefficient_1896_0775
  · exact coefficient_1896_0830
  · exact coefficient_1896_0880
  · exact coefficient_1896_0933
  · exact coefficient_1896_1896
  · exact coefficient_1896_1994

theorem coverage_row1896 :
    checkPairCoverage directData pair1896 = true := by
  apply row_coverage_of_columns directData pair1896 columns217
    (by rw [pair_query1896.xor, columns_query217])
    ⟨7, by decide⟩
  exact pair_query1896.decode

theorem row_a039_c063 : integerRowAt 39 63 = true := by
  exact integerRowAt_of_checked 39 63 (by decide) checked_row1896

theorem coverage_a039_c063 : pairCoverageAt 39 63 = true := by
  exact pairCoverageAt_of_checked 39 63 (by decide) coverage_row1896

theorem checked_row1897 :
    checkIntSupportedRow integerGrams directData pair1897 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1897.xor, columns_query155, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1897_0185
  · exact coefficient_1897_0985
  · exact coefficient_1897_1036
  · exact coefficient_1897_1082
  · exact coefficient_1897_1131
  · exact coefficient_1897_1406
  · exact coefficient_1897_1671
  · exact coefficient_1897_1897
  · exact coefficient_1897_2017

theorem coverage_row1897 :
    checkPairCoverage directData pair1897 = true := by
  apply row_coverage_of_columns directData pair1897 columns155
    (by rw [pair_query1897.xor, columns_query155])
    ⟨7, by decide⟩
  exact pair_query1897.decode

theorem row_a039_c064 : integerRowAt 39 64 = true := by
  exact integerRowAt_of_checked 39 64 (by decide) checked_row1897

theorem coverage_a039_c064 : pairCoverageAt 39 64 = true := by
  exact pairCoverageAt_of_checked 39 64 (by decide) coverage_row1897

theorem checked_row1898 :
    checkIntSupportedRow integerGrams directData pair1898 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1898.xor, columns_query187, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1898_0186
  · exact coefficient_1898_1091
  · exact coefficient_1898_1314
  · exact coefficient_1898_1358
  · exact coefficient_1898_1397
  · exact coefficient_1898_1439
  · exact coefficient_1898_1670
  · exact coefficient_1898_1898
  · exact coefficient_1898_2039

theorem coverage_row1898 :
    checkPairCoverage directData pair1898 = true := by
  apply row_coverage_of_columns directData pair1898 columns187
    (by rw [pair_query1898.xor, columns_query187])
    ⟨7, by decide⟩
  exact pair_query1898.decode

theorem row_a039_c065 : integerRowAt 39 65 = true := by
  exact integerRowAt_of_checked 39 65 (by decide) checked_row1898

theorem coverage_a039_c065 : pairCoverageAt 39 65 = true := by
  exact pairCoverageAt_of_checked 39 65 (by decide) coverage_row1898

theorem checked_row1899 :
    checkIntSupportedRow integerGrams directData pair1899 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1899.xor, columns_query185, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1899_0187
  · exact coefficient_1899_1090
  · exact coefficient_1899_1404
  · exact coefficient_1899_1594
  · exact coefficient_1899_1631
  · exact coefficient_1899_1663
  · exact coefficient_1899_1698
  · exact coefficient_1899_1899
  · exact coefficient_1899_2060

theorem coverage_row1899 :
    checkPairCoverage directData pair1899 = true := by
  apply row_coverage_of_columns directData pair1899 columns185
    (by rw [pair_query1899.xor, columns_query185])
    ⟨7, by decide⟩
  exact pair_query1899.decode

theorem row_a039_c066 : integerRowAt 39 66 = true := by
  exact integerRowAt_of_checked 39 66 (by decide) checked_row1899

theorem coverage_a039_c066 : pairCoverageAt 39 66 = true := by
  exact pairCoverageAt_of_checked 39 66 (by decide) coverage_row1899

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
