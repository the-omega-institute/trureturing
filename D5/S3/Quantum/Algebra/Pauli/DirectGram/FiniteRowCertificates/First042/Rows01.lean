/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a042_c056 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/Rows01.row_a042_c056
   digest: Exact row_a042_c056 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Columns30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1967 :
    checkIntSupportedRow integerGrams directData pair1967 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1967.xor, columns_query116, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1967_0566
  · exact coefficient_1967_1241
  · exact coefficient_1967_1534
  · exact coefficient_1967_1607
  · exact coefficient_1967_1746
  · exact coefficient_1967_1772
  · exact coefficient_1967_1807
  · exact coefficient_1967_1967
  · exact coefficient_1967_2053

theorem coverage_row1967 :
    checkPairCoverage directData pair1967 = true := by
  apply row_coverage_of_columns directData pair1967 columns116
    (by rw [pair_query1967.xor, columns_query116])
    ⟨7, by decide⟩
  exact pair_query1967.decode

theorem row_a042_c056 : integerRowAt 42 56 = true := by
  exact integerRowAt_of_checked 42 56 (by decide) checked_row1967

theorem coverage_a042_c056 : pairCoverageAt 42 56 = true := by
  exact pairCoverageAt_of_checked 42 56 (by decide) coverage_row1967

theorem checked_row1968 :
    checkIntSupportedRow integerGrams directData pair1968 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1968.xor, columns_query085, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1968_0052
  · exact coefficient_1968_0311
  · exact coefficient_1968_0547
  · exact coefficient_1968_0606
  · exact coefficient_1968_0664
  · exact coefficient_1968_0721
  · exact coefficient_1968_0777
  · exact coefficient_1968_1230
  · exact coefficient_1968_1525
  · exact coefficient_1968_1771
  · exact coefficient_1968_1838
  · exact coefficient_1968_1949
  · exact coefficient_1968_1968
  · exact coefficient_1968_1996

theorem coverage_row1968 :
    checkPairCoverage directData pair1968 = true := by
  apply row_coverage_of_columns directData pair1968 columns085
    (by rw [pair_query1968.xor, columns_query085])
    ⟨12, by decide⟩
  exact pair_query1968.decode

theorem row_a042_c057 : integerRowAt 42 57 = true := by
  exact integerRowAt_of_checked 42 57 (by decide) checked_row1968

theorem coverage_a042_c057 : pairCoverageAt 42 57 = true := by
  exact pairCoverageAt_of_checked 42 57 (by decide) coverage_row1968

theorem checked_row1969 :
    checkIntSupportedRow integerGrams directData pair1969 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1969.xor, columns_query093, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1969_0118
  · exact coefficient_1969_0373
  · exact coefficient_1969_0548
  · exact coefficient_1969_0605
  · exact coefficient_1969_0665
  · exact coefficient_1969_0720
  · exact coefficient_1969_0831
  · exact coefficient_1969_1867
  · exact coefficient_1969_1969

theorem coverage_row1969 :
    checkPairCoverage directData pair1969 = true := by
  apply row_coverage_of_columns directData pair1969 columns093
    (by rw [pair_query1969.xor, columns_query093])
    ⟨8, by decide⟩
  exact pair_query1969.decode

theorem row_a042_c058 : integerRowAt 42 58 = true := by
  exact integerRowAt_of_checked 42 58 (by decide) checked_row1969

theorem coverage_a042_c058 : pairCoverageAt 42 58 = true := by
  exact pairCoverageAt_of_checked 42 58 (by decide) coverage_row1969

theorem checked_row1970 :
    checkIntSupportedRow integerGrams directData pair1970 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1970.xor, columns_query221, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1970_0183
  · exact coefficient_1970_0434
  · exact coefficient_1970_0549
  · exact coefficient_1970_0608
  · exact coefficient_1970_0662
  · exact coefficient_1970_0719
  · exact coefficient_1970_0884
  · exact coefficient_1970_1895
  · exact coefficient_1970_1970

theorem coverage_row1970 :
    checkPairCoverage directData pair1970 = true := by
  apply row_coverage_of_columns directData pair1970 columns221
    (by rw [pair_query1970.xor, columns_query221])
    ⟨8, by decide⟩
  exact pair_query1970.decode

theorem row_a042_c059 : integerRowAt 42 59 = true := by
  exact integerRowAt_of_checked 42 59 (by decide) checked_row1970

theorem coverage_a042_c059 : pairCoverageAt 42 59 = true := by
  exact pairCoverageAt_of_checked 42 59 (by decide) coverage_row1970

theorem checked_row1971 :
    checkIntSupportedRow integerGrams directData pair1971 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1971.xor, columns_query213, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1971_0247
  · exact coefficient_1971_0494
  · exact coefficient_1971_0550
  · exact coefficient_1971_0607
  · exact coefficient_1971_0663
  · exact coefficient_1971_0718
  · exact coefficient_1971_0936
  · exact coefficient_1971_1922
  · exact coefficient_1971_1971

theorem coverage_row1971 :
    checkPairCoverage directData pair1971 = true := by
  apply row_coverage_of_columns directData pair1971 columns213
    (by rw [pair_query1971.xor, columns_query213])
    ⟨8, by decide⟩
  exact pair_query1971.decode

theorem row_a042_c060 : integerRowAt 42 60 = true := by
  exact integerRowAt_of_checked 42 60 (by decide) checked_row1971

theorem coverage_a042_c060 : pairCoverageAt 42 60 = true := by
  exact pairCoverageAt_of_checked 42 60 (by decide) coverage_row1971

theorem checked_row1972 :
    checkIntSupportedRow integerGrams directData pair1972 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1972.xor, columns_query081, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1972_0053
  · exact coefficient_1972_0310
  · exact coefficient_1972_0551
  · exact coefficient_1972_0773
  · exact coefficient_1972_0828
  · exact coefficient_1972_0882
  · exact coefficient_1972_0935
  · exact coefficient_1972_1275
  · exact coefficient_1972_1563
  · exact coefficient_1972_1802
  · exact coefficient_1972_1839
  · exact coefficient_1972_1948
  · exact coefficient_1972_1972
  · exact coefficient_1972_1992

theorem coverage_row1972 :
    checkPairCoverage directData pair1972 = true := by
  apply row_coverage_of_columns directData pair1972 columns081
    (by rw [pair_query1972.xor, columns_query081])
    ⟨12, by decide⟩
  exact pair_query1972.decode

theorem row_a042_c061 : integerRowAt 42 61 = true := by
  exact integerRowAt_of_checked 42 61 (by decide) checked_row1972

theorem coverage_a042_c061 : pairCoverageAt 42 61 = true := by
  exact pairCoverageAt_of_checked 42 61 (by decide) coverage_row1972

theorem checked_row1973 :
    checkIntSupportedRow integerGrams directData pair1973 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1973.xor, columns_query017, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1973_0047
  · exact coefficient_1973_0114
  · exact coefficient_1973_0180
  · exact coefficient_1973_0245
  · exact coefficient_1973_0309
  · exact coefficient_1973_0552
  · exact coefficient_1973_0779
  · exact coefficient_1973_0990
  · exact coefficient_1973_1320
  · exact coefficient_1973_1601
  · exact coefficient_1973_1833
  · exact coefficient_1973_1863
  · exact coefficient_1973_1892
  · exact coefficient_1973_1920
  · exact coefficient_1973_1947
  · exact coefficient_1973_1973
  · exact coefficient_1973_1998
  · exact coefficient_1973_2022
  · exact coefficient_1973_2045
  · exact coefficient_1973_2067

theorem coverage_row1973 :
    checkPairCoverage directData pair1973 = true := by
  apply row_coverage_of_columns directData pair1973 columns017
    (by rw [pair_query1973.xor, columns_query017])
    ⟨15, by decide⟩
  exact pair_query1973.decode

theorem row_a042_c062 : integerRowAt 42 62 = true := by
  exact integerRowAt_of_checked 42 62 (by decide) checked_row1973

theorem coverage_a042_c062 : pairCoverageAt 42 62 = true := by
  exact pairCoverageAt_of_checked 42 62 (by decide) coverage_row1973

theorem checked_row1974 :
    checkIntSupportedRow integerGrams directData pair1974 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1974.xor, columns_query021, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1974_0051
  · exact coefficient_1974_0305
  · exact coefficient_1974_0368
  · exact coefficient_1974_0430
  · exact coefficient_1974_0491
  · exact coefficient_1974_0553
  · exact coefficient_1974_0778
  · exact coefficient_1974_1184
  · exact coefficient_1974_1486
  · exact coefficient_1974_1739
  · exact coefficient_1974_1837
  · exact coefficient_1974_1943
  · exact coefficient_1974_1974
  · exact coefficient_1974_1997

theorem coverage_row1974 :
    checkPairCoverage directData pair1974 = true := by
  apply row_coverage_of_columns directData pair1974 columns021
    (by rw [pair_query1974.xor, columns_query021])
    ⟨12, by decide⟩
  exact pair_query1974.decode

theorem row_a042_c063 : integerRowAt 42 63 = true := by
  exact integerRowAt_of_checked 42 63 (by decide) checked_row1974

theorem coverage_a042_c063 : pairCoverageAt 42 63 = true := by
  exact pairCoverageAt_of_checked 42 63 (by decide) coverage_row1974

theorem checked_row1975 :
    checkIntSupportedRow integerGrams directData pair1975 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1975.xor, columns_query087, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1975_0554
  · exact coefficient_1975_0988
  · exact coefficient_1975_1183
  · exact coefficient_1975_1223
  · exact coefficient_1975_1272
  · exact coefficient_1975_1526
  · exact coefficient_1975_1770
  · exact coefficient_1975_1975
  · exact coefficient_1975_2020

theorem coverage_row1975 :
    checkPairCoverage directData pair1975 = true := by
  apply row_coverage_of_columns directData pair1975 columns087
    (by rw [pair_query1975.xor, columns_query087])
    ⟨7, by decide⟩
  exact pair_query1975.decode

theorem row_a042_c064 : integerRowAt 42 64 = true := by
  exact integerRowAt_of_checked 42 64 (by decide) checked_row1975

theorem coverage_a042_c064 : pairCoverageAt 42 64 = true := by
  exact pairCoverageAt_of_checked 42 64 (by decide) coverage_row1975

theorem checked_row1976 :
    checkIntSupportedRow integerGrams directData pair1976 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1976.xor, columns_query119, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1976_0555
  · exact coefficient_1976_1232
  · exact coefficient_1976_1317
  · exact coefficient_1976_1484
  · exact coefficient_1976_1517
  · exact coefficient_1976_1559
  · exact coefficient_1976_1769
  · exact coefficient_1976_1976
  · exact coefficient_1976_2042

theorem coverage_row1976 :
    checkPairCoverage directData pair1976 = true := by
  apply row_coverage_of_columns directData pair1976 columns119
    (by rw [pair_query1976.xor, columns_query119])
    ⟨7, by decide⟩
  exact pair_query1976.decode

theorem row_a042_c065 : integerRowAt 42 65 = true := by
  exact integerRowAt_of_checked 42 65 (by decide) checked_row1976

theorem coverage_a042_c065 : pairCoverageAt 42 65 = true := by
  exact pairCoverageAt_of_checked 42 65 (by decide) coverage_row1976

theorem checked_row1977 :
    checkIntSupportedRow integerGrams directData pair1977 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1977.xor, columns_query117, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1977_0556
  · exact coefficient_1977_1231
  · exact coefficient_1977_1524
  · exact coefficient_1977_1597
  · exact coefficient_1977_1736
  · exact coefficient_1977_1762
  · exact coefficient_1977_1797
  · exact coefficient_1977_1977
  · exact coefficient_1977_2063

theorem coverage_row1977 :
    checkPairCoverage directData pair1977 = true := by
  apply row_coverage_of_columns directData pair1977 columns117
    (by rw [pair_query1977.xor, columns_query117])
    ⟨7, by decide⟩
  exact pair_query1977.decode

theorem row_a042_c066 : integerRowAt 42 66 = true := by
  exact integerRowAt_of_checked 42 66 (by decide) checked_row1977

theorem coverage_a042_c066 : pairCoverageAt 42 66 = true := by
  exact pairCoverageAt_of_checked 42 66 (by decide) coverage_row1977

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
