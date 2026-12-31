/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a044_c058 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/Rows01.row_a044_c058
   digest: Exact row_a044_c058 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First044.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row2016 :
    checkIntSupportedRow integerGrams directData pair2016 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2016.xor, columns_query027, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2016_0120
  · exact coefficient_2016_0984
  · exact coefficient_2016_1033
  · exact coefficient_2016_1085
  · exact coefficient_2016_1132
  · exact coefficient_2016_1364
  · exact coefficient_2016_1636
  · exact coefficient_2016_1869
  · exact coefficient_2016_2016

theorem coverage_row2016 :
    checkPairCoverage directData pair2016 = true := by
  apply row_coverage_of_columns directData pair2016 columns027
    (by rw [pair_query2016.xor, columns_query027])
    ⟨8, by decide⟩
  exact pair_query2016.decode

theorem row_a044_c058 : integerRowAt 44 58 = true := by
  exact integerRowAt_of_checked 44 58 (by decide) checked_row2016

theorem coverage_a044_c058 : pairCoverageAt 44 58 = true := by
  exact pairCoverageAt_of_checked 44 58 (by decide) coverage_row2016

theorem checked_row2017 :
    checkIntSupportedRow integerGrams directData pair2017 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2017.xor, columns_query155, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2017_0185
  · exact coefficient_2017_0985
  · exact coefficient_2017_1036
  · exact coefficient_2017_1082
  · exact coefficient_2017_1131
  · exact coefficient_2017_1406
  · exact coefficient_2017_1671
  · exact coefficient_2017_1897
  · exact coefficient_2017_2017

theorem coverage_row2017 :
    checkPairCoverage directData pair2017 = true := by
  apply row_coverage_of_columns directData pair2017 columns155
    (by rw [pair_query2017.xor, columns_query155])
    ⟨8, by decide⟩
  exact pair_query2017.decode

theorem row_a044_c059 : integerRowAt 44 59 = true := by
  exact integerRowAt_of_checked 44 59 (by decide) checked_row2017

theorem coverage_a044_c059 : pairCoverageAt 44 59 = true := by
  exact pairCoverageAt_of_checked 44 59 (by decide) coverage_row2017

theorem checked_row2018 :
    checkIntSupportedRow integerGrams directData pair2018 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2018.xor, columns_query147, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2018_0249
  · exact coefficient_2018_0986
  · exact coefficient_2018_1035
  · exact coefficient_2018_1083
  · exact coefficient_2018_1130
  · exact coefficient_2018_1447
  · exact coefficient_2018_1705
  · exact coefficient_2018_1924
  · exact coefficient_2018_2018

theorem coverage_row2018 :
    checkPairCoverage directData pair2018 = true := by
  apply row_coverage_of_columns directData pair2018 columns147
    (by rw [pair_query2018.xor, columns_query147])
    ⟨8, by decide⟩
  exact pair_query2018.decode

theorem row_a044_c060 : integerRowAt 44 60 = true := by
  exact integerRowAt_of_checked 44 60 (by decide) checked_row2018

theorem coverage_a044_c060 : pairCoverageAt 44 60 = true := by
  exact pairCoverageAt_of_checked 44 60 (by decide) coverage_row2018

theorem checked_row2019 :
    checkIntSupportedRow integerGrams directData pair2019 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2019.xor, columns_query023, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2019_0312
  · exact coefficient_2019_0987
  · exact coefficient_2019_1177
  · exact coefficient_2019_1229
  · exact coefficient_2019_1273
  · exact coefficient_2019_1487
  · exact coefficient_2019_1738
  · exact coefficient_2019_1950
  · exact coefficient_2019_2019

theorem coverage_row2019 :
    checkPairCoverage directData pair2019 = true := by
  apply row_coverage_of_columns directData pair2019 columns023
    (by rw [pair_query2019.xor, columns_query023])
    ⟨8, by decide⟩
  exact pair_query2019.decode

theorem row_a044_c061 : integerRowAt 44 61 = true := by
  exact integerRowAt_of_checked 44 61 (by decide) checked_row2019

theorem coverage_a044_c061 : pairCoverageAt 44 61 = true := by
  exact pairCoverageAt_of_checked 44 61 (by decide) coverage_row2019

theorem checked_row2020 :
    checkIntSupportedRow integerGrams directData pair2020 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2020.xor, columns_query087, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2020_0554
  · exact coefficient_2020_0988
  · exact coefficient_2020_1183
  · exact coefficient_2020_1223
  · exact coefficient_2020_1272
  · exact coefficient_2020_1526
  · exact coefficient_2020_1770
  · exact coefficient_2020_1975
  · exact coefficient_2020_2020

theorem coverage_row2020 :
    checkPairCoverage directData pair2020 = true := by
  apply row_coverage_of_columns directData pair2020 columns087
    (by rw [pair_query2020.xor, columns_query087])
    ⟨8, by decide⟩
  exact pair_query2020.decode

theorem row_a044_c062 : integerRowAt 44 62 = true := by
  exact integerRowAt_of_checked 44 62 (by decide) checked_row2020

theorem coverage_a044_c062 : pairCoverageAt 44 62 = true := by
  exact pairCoverageAt_of_checked 44 62 (by decide) coverage_row2020

theorem checked_row2021 :
    checkIntSupportedRow integerGrams directData pair2021 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2021.xor, columns_query083, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2021_0780
  · exact coefficient_2021_0989
  · exact coefficient_2021_1182
  · exact coefficient_2021_1227
  · exact coefficient_2021_1268
  · exact coefficient_2021_1564
  · exact coefficient_2021_1801
  · exact coefficient_2021_1999
  · exact coefficient_2021_2021

theorem coverage_row2021 :
    checkPairCoverage directData pair2021 = true := by
  apply row_coverage_of_columns directData pair2021 columns083
    (by rw [pair_query2021.xor, columns_query083])
    ⟨8, by decide⟩
  exact pair_query2021.decode

theorem row_a044_c063 : integerRowAt 44 63 = true := by
  exact integerRowAt_of_checked 44 63 (by decide) checked_row2021

theorem coverage_a044_c063 : pairCoverageAt 44 63 = true := by
  exact pairCoverageAt_of_checked 44 63 (by decide) coverage_row2021

theorem checked_row2022 :
    checkIntSupportedRow integerGrams directData pair2022 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2022.xor, columns_query017, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2022_0047
  · exact coefficient_2022_0114
  · exact coefficient_2022_0180
  · exact coefficient_2022_0245
  · exact coefficient_2022_0309
  · exact coefficient_2022_0552
  · exact coefficient_2022_0779
  · exact coefficient_2022_0990
  · exact coefficient_2022_1320
  · exact coefficient_2022_1601
  · exact coefficient_2022_1833
  · exact coefficient_2022_1863
  · exact coefficient_2022_1892
  · exact coefficient_2022_1920
  · exact coefficient_2022_1947
  · exact coefficient_2022_1973
  · exact coefficient_2022_1998
  · exact coefficient_2022_2022
  · exact coefficient_2022_2045
  · exact coefficient_2022_2067

theorem coverage_row2022 :
    checkPairCoverage directData pair2022 = true := by
  apply row_coverage_of_columns directData pair2022 columns017
    (by rw [pair_query2022.xor, columns_query017])
    ⟨17, by decide⟩
  exact pair_query2022.decode

theorem row_a044_c064 : integerRowAt 44 64 = true := by
  exact integerRowAt_of_checked 44 64 (by decide) checked_row2022

theorem coverage_a044_c064 : pairCoverageAt 44 64 = true := by
  exact pairCoverageAt_of_checked 44 64 (by decide) coverage_row2022

theorem checked_row2023 :
    checkIntSupportedRow integerGrams directData pair2023 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2023.xor, columns_query049, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2023_0056
  · exact coefficient_2023_0991
  · exact coefficient_2023_1319
  · exact coefficient_2023_1592
  · exact coefficient_2023_1629
  · exact coefficient_2023_1665
  · exact coefficient_2023_1700
  · exact coefficient_2023_1734
  · exact coefficient_2023_1767
  · exact coefficient_2023_1799
  · exact coefficient_2023_1842
  · exact coefficient_2023_2023
  · exact coefficient_2023_2044
  · exact coefficient_2023_2058

theorem coverage_row2023 :
    checkPairCoverage directData pair2023 = true := by
  apply row_coverage_of_columns directData pair2023 columns049
    (by rw [pair_query2023.xor, columns_query049])
    ⟨11, by decide⟩
  exact pair_query2023.decode

theorem row_a044_c065 : integerRowAt 44 65 = true := by
  exact integerRowAt_of_checked 44 65 (by decide) checked_row2023

theorem coverage_a044_c065 : pairCoverageAt 44 65 = true := by
  exact pairCoverageAt_of_checked 44 65 (by decide) coverage_row2023

theorem checked_row2024 :
    checkIntSupportedRow integerGrams directData pair2024 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2024.xor, columns_query051, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2024_0055
  · exact coefficient_2024_0992
  · exact coefficient_2024_1312
  · exact coefficient_2024_1356
  · exact coefficient_2024_1399
  · exact coefficient_2024_1441
  · exact coefficient_2024_1482
  · exact coefficient_2024_1522
  · exact coefficient_2024_1561
  · exact coefficient_2024_1599
  · exact coefficient_2024_1841
  · exact coefficient_2024_2024
  · exact coefficient_2024_2037
  · exact coefficient_2024_2065

theorem coverage_row2024 :
    checkPairCoverage directData pair2024 = true := by
  apply row_coverage_of_columns directData pair2024 columns051
    (by rw [pair_query2024.xor, columns_query051])
    ⟨11, by decide⟩
  exact pair_query2024.decode

theorem row_a044_c066 : integerRowAt 44 66 = true := by
  exact integerRowAt_of_checked 44 66 (by decide) checked_row2024

theorem coverage_a044_c066 : pairCoverageAt 44 66 = true := by
  exact pairCoverageAt_of_checked 44 66 (by decide) coverage_row2024

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
