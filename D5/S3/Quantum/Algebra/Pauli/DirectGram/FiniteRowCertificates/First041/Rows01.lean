/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a041_c055 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/Rows01.row_a041_c055
   digest: Exact row_a041_c055 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First041.Columns31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1941 :
    checkIntSupportedRow integerGrams directData pair1941 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1941.xor, columns_query054, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1941_0323
  · exact coefficient_1941_1196
  · exact coefficient_1941_1326
  · exact coefficient_1941_1488
  · exact coefficient_1941_1533
  · exact coefficient_1941_1570
  · exact coefficient_1941_1747
  · exact coefficient_1941_1941
  · exact coefficient_1941_2031

theorem coverage_row1941 :
    checkPairCoverage directData pair1941 = true := by
  apply row_coverage_of_columns directData pair1941 columns054
    (by rw [pair_query1941.xor, columns_query054])
    ⟨7, by decide⟩
  exact pair_query1941.decode

theorem row_a041_c055 : integerRowAt 41 55 = true := by
  exact integerRowAt_of_checked 41 55 (by decide) checked_row1941

theorem coverage_a041_c055 : pairCoverageAt 41 55 = true := by
  exact pairCoverageAt_of_checked 41 55 (by decide) coverage_row1941

theorem checked_row1942 :
    checkIntSupportedRow integerGrams directData pair1942 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1942.xor, columns_query052, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1942_0324
  · exact coefficient_1942_1195
  · exact coefficient_1942_1495
  · exact coefficient_1942_1606
  · exact coefficient_1942_1740
  · exact coefficient_1942_1778
  · exact coefficient_1942_1808
  · exact coefficient_1942_1942
  · exact coefficient_1942_2052

theorem coverage_row1942 :
    checkPairCoverage directData pair1942 = true := by
  apply row_coverage_of_columns directData pair1942 columns052
    (by rw [pair_query1942.xor, columns_query052])
    ⟨7, by decide⟩
  exact pair_query1942.decode

theorem row_a041_c056 : integerRowAt 41 56 = true := by
  exact integerRowAt_of_checked 41 56 (by decide) checked_row1942

theorem coverage_a041_c056 : pairCoverageAt 41 56 = true := by
  exact pairCoverageAt_of_checked 41 56 (by decide) coverage_row1942

theorem checked_row1943 :
    checkIntSupportedRow integerGrams directData pair1943 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1943.xor, columns_query021, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1943_0051
  · exact coefficient_1943_0305
  · exact coefficient_1943_0368
  · exact coefficient_1943_0430
  · exact coefficient_1943_0491
  · exact coefficient_1943_0553
  · exact coefficient_1943_0778
  · exact coefficient_1943_1184
  · exact coefficient_1943_1486
  · exact coefficient_1943_1739
  · exact coefficient_1943_1837
  · exact coefficient_1943_1943
  · exact coefficient_1943_1974
  · exact coefficient_1943_1997

theorem coverage_row1943 :
    checkPairCoverage directData pair1943 = true := by
  apply row_coverage_of_columns directData pair1943 columns021
    (by rw [pair_query1943.xor, columns_query021])
    ⟨11, by decide⟩
  exact pair_query1943.decode

theorem row_a041_c057 : integerRowAt 41 57 = true := by
  exact integerRowAt_of_checked 41 57 (by decide) checked_row1943

theorem coverage_a041_c057 : pairCoverageAt 41 57 = true := by
  exact pairCoverageAt_of_checked 41 57 (by decide) coverage_row1943

theorem checked_row1944 :
    checkIntSupportedRow integerGrams directData pair1944 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1944.xor, columns_query029, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1944_0117
  · exact coefficient_1944_0306
  · exact coefficient_1944_0367
  · exact coefficient_1944_0431
  · exact coefficient_1944_0490
  · exact coefficient_1944_0611
  · exact coefficient_1944_0832
  · exact coefficient_1944_1866
  · exact coefficient_1944_1944

theorem coverage_row1944 :
    checkPairCoverage directData pair1944 = true := by
  apply row_coverage_of_columns directData pair1944 columns029
    (by rw [pair_query1944.xor, columns_query029])
    ⟨8, by decide⟩
  exact pair_query1944.decode

theorem row_a041_c058 : integerRowAt 41 58 = true := by
  exact integerRowAt_of_checked 41 58 (by decide) checked_row1944

theorem coverage_a041_c058 : pairCoverageAt 41 58 = true := by
  exact pairCoverageAt_of_checked 41 58 (by decide) coverage_row1944

theorem checked_row1945 :
    checkIntSupportedRow integerGrams directData pair1945 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1945.xor, columns_query157, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1945_0182
  · exact coefficient_1945_0307
  · exact coefficient_1945_0370
  · exact coefficient_1945_0428
  · exact coefficient_1945_0489
  · exact coefficient_1945_0668
  · exact coefficient_1945_0885
  · exact coefficient_1945_1894
  · exact coefficient_1945_1945

theorem coverage_row1945 :
    checkPairCoverage directData pair1945 = true := by
  apply row_coverage_of_columns directData pair1945 columns157
    (by rw [pair_query1945.xor, columns_query157])
    ⟨8, by decide⟩
  exact pair_query1945.decode

theorem row_a041_c059 : integerRowAt 41 59 = true := by
  exact integerRowAt_of_checked 41 59 (by decide) checked_row1945

theorem coverage_a041_c059 : pairCoverageAt 41 59 = true := by
  exact pairCoverageAt_of_checked 41 59 (by decide) coverage_row1945

theorem checked_row1946 :
    checkIntSupportedRow integerGrams directData pair1946 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1946.xor, columns_query149, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1946_0246
  · exact coefficient_1946_0308
  · exact coefficient_1946_0369
  · exact coefficient_1946_0429
  · exact coefficient_1946_0488
  · exact coefficient_1946_0724
  · exact coefficient_1946_0937
  · exact coefficient_1946_1921
  · exact coefficient_1946_1946

theorem coverage_row1946 :
    checkPairCoverage directData pair1946 = true := by
  apply row_coverage_of_columns directData pair1946 columns149
    (by rw [pair_query1946.xor, columns_query149])
    ⟨8, by decide⟩
  exact pair_query1946.decode

theorem row_a041_c060 : integerRowAt 41 60 = true := by
  exact integerRowAt_of_checked 41 60 (by decide) checked_row1946

theorem coverage_a041_c060 : pairCoverageAt 41 60 = true := by
  exact pairCoverageAt_of_checked 41 60 (by decide) coverage_row1946

theorem checked_row1947 :
    checkIntSupportedRow integerGrams directData pair1947 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1947.xor, columns_query017, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1947_0047
  · exact coefficient_1947_0114
  · exact coefficient_1947_0180
  · exact coefficient_1947_0245
  · exact coefficient_1947_0309
  · exact coefficient_1947_0552
  · exact coefficient_1947_0779
  · exact coefficient_1947_0990
  · exact coefficient_1947_1320
  · exact coefficient_1947_1601
  · exact coefficient_1947_1833
  · exact coefficient_1947_1863
  · exact coefficient_1947_1892
  · exact coefficient_1947_1920
  · exact coefficient_1947_1947
  · exact coefficient_1947_1973
  · exact coefficient_1947_1998
  · exact coefficient_1947_2022
  · exact coefficient_1947_2045
  · exact coefficient_1947_2067

theorem coverage_row1947 :
    checkPairCoverage directData pair1947 = true := by
  apply row_coverage_of_columns directData pair1947 columns017
    (by rw [pair_query1947.xor, columns_query017])
    ⟨14, by decide⟩
  exact pair_query1947.decode

theorem row_a041_c061 : integerRowAt 41 61 = true := by
  exact integerRowAt_of_checked 41 61 (by decide) checked_row1947

theorem coverage_a041_c061 : pairCoverageAt 41 61 = true := by
  exact pairCoverageAt_of_checked 41 61 (by decide) coverage_row1947

theorem checked_row1948 :
    checkIntSupportedRow integerGrams directData pair1948 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1948.xor, columns_query081, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1948_0053
  · exact coefficient_1948_0310
  · exact coefficient_1948_0551
  · exact coefficient_1948_0773
  · exact coefficient_1948_0828
  · exact coefficient_1948_0882
  · exact coefficient_1948_0935
  · exact coefficient_1948_1275
  · exact coefficient_1948_1563
  · exact coefficient_1948_1802
  · exact coefficient_1948_1839
  · exact coefficient_1948_1948
  · exact coefficient_1948_1972
  · exact coefficient_1948_1992

theorem coverage_row1948 :
    checkPairCoverage directData pair1948 = true := by
  apply row_coverage_of_columns directData pair1948 columns081
    (by rw [pair_query1948.xor, columns_query081])
    ⟨11, by decide⟩
  exact pair_query1948.decode

theorem row_a041_c062 : integerRowAt 41 62 = true := by
  exact integerRowAt_of_checked 41 62 (by decide) checked_row1948

theorem coverage_a041_c062 : pairCoverageAt 41 62 = true := by
  exact pairCoverageAt_of_checked 41 62 (by decide) coverage_row1948

theorem checked_row1949 :
    checkIntSupportedRow integerGrams directData pair1949 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1949.xor, columns_query085, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1949_0052
  · exact coefficient_1949_0311
  · exact coefficient_1949_0547
  · exact coefficient_1949_0606
  · exact coefficient_1949_0664
  · exact coefficient_1949_0721
  · exact coefficient_1949_0777
  · exact coefficient_1949_1230
  · exact coefficient_1949_1525
  · exact coefficient_1949_1771
  · exact coefficient_1949_1838
  · exact coefficient_1949_1949
  · exact coefficient_1949_1968
  · exact coefficient_1949_1996

theorem coverage_row1949 :
    checkPairCoverage directData pair1949 = true := by
  apply row_coverage_of_columns directData pair1949 columns085
    (by rw [pair_query1949.xor, columns_query085])
    ⟨11, by decide⟩
  exact pair_query1949.decode

theorem row_a041_c063 : integerRowAt 41 63 = true := by
  exact integerRowAt_of_checked 41 63 (by decide) checked_row1949

theorem coverage_a041_c063 : pairCoverageAt 41 63 = true := by
  exact pairCoverageAt_of_checked 41 63 (by decide) coverage_row1949

theorem checked_row1950 :
    checkIntSupportedRow integerGrams directData pair1950 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1950.xor, columns_query023, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1950_0312
  · exact coefficient_1950_0987
  · exact coefficient_1950_1177
  · exact coefficient_1950_1229
  · exact coefficient_1950_1273
  · exact coefficient_1950_1487
  · exact coefficient_1950_1738
  · exact coefficient_1950_1950
  · exact coefficient_1950_2019

theorem coverage_row1950 :
    checkPairCoverage directData pair1950 = true := by
  apply row_coverage_of_columns directData pair1950 columns023
    (by rw [pair_query1950.xor, columns_query023])
    ⟨7, by decide⟩
  exact pair_query1950.decode

theorem row_a041_c064 : integerRowAt 41 64 = true := by
  exact integerRowAt_of_checked 41 64 (by decide) checked_row1950

theorem coverage_a041_c064 : pairCoverageAt 41 64 = true := by
  exact pairCoverageAt_of_checked 41 64 (by decide) coverage_row1950

theorem checked_row1951 :
    checkIntSupportedRow integerGrams directData pair1951 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1951.xor, columns_query055, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1951_0313
  · exact coefficient_1951_1186
  · exact coefficient_1951_1316
  · exact coefficient_1951_1478
  · exact coefficient_1951_1523
  · exact coefficient_1951_1560
  · exact coefficient_1951_1737
  · exact coefficient_1951_1951
  · exact coefficient_1951_2041

theorem coverage_row1951 :
    checkPairCoverage directData pair1951 = true := by
  apply row_coverage_of_columns directData pair1951 columns055
    (by rw [pair_query1951.xor, columns_query055])
    ⟨7, by decide⟩
  exact pair_query1951.decode

theorem row_a041_c065 : integerRowAt 41 65 = true := by
  exact integerRowAt_of_checked 41 65 (by decide) checked_row1951

theorem coverage_a041_c065 : pairCoverageAt 41 65 = true := by
  exact pairCoverageAt_of_checked 41 65 (by decide) coverage_row1951

theorem checked_row1952 :
    checkIntSupportedRow integerGrams directData pair1952 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1952.xor, columns_query053, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1952_0314
  · exact coefficient_1952_1185
  · exact coefficient_1952_1485
  · exact coefficient_1952_1596
  · exact coefficient_1952_1730
  · exact coefficient_1952_1768
  · exact coefficient_1952_1798
  · exact coefficient_1952_1952
  · exact coefficient_1952_2062

theorem coverage_row1952 :
    checkPairCoverage directData pair1952 = true := by
  apply row_coverage_of_columns directData pair1952 columns053
    (by rw [pair_query1952.xor, columns_query053])
    ⟨7, by decide⟩
  exact pair_query1952.decode

theorem row_a041_c066 : integerRowAt 41 66 = true := by
  exact integerRowAt_of_checked 41 66 (by decide) checked_row1952

theorem coverage_a041_c066 : pairCoverageAt 41 66 = true := by
  exact pairCoverageAt_of_checked 41 66 (by decide) coverage_row1952

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
