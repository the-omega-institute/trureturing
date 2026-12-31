/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/Rows01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a043_c057 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/Rows01.row_a043_c057
   digest: Exact row_a043_c057 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1992 :
    checkIntSupportedRow integerGrams directData pair1992 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1992.xor, columns_query081, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1992_0053
  · exact coefficient_1992_0310
  · exact coefficient_1992_0551
  · exact coefficient_1992_0773
  · exact coefficient_1992_0828
  · exact coefficient_1992_0882
  · exact coefficient_1992_0935
  · exact coefficient_1992_1275
  · exact coefficient_1992_1563
  · exact coefficient_1992_1802
  · exact coefficient_1992_1839
  · exact coefficient_1992_1948
  · exact coefficient_1992_1972
  · exact coefficient_1992_1992

theorem coverage_row1992 :
    checkPairCoverage directData pair1992 = true := by
  apply row_coverage_of_columns directData pair1992 columns081
    (by rw [pair_query1992.xor, columns_query081])
    ⟨13, by decide⟩
  exact pair_query1992.decode

theorem row_a043_c057 : integerRowAt 43 57 = true := by
  exact integerRowAt_of_checked 43 57 (by decide) checked_row1992

theorem coverage_a043_c057 : pairCoverageAt 43 57 = true := by
  exact pairCoverageAt_of_checked 43 57 (by decide) coverage_row1992

theorem checked_row1993 :
    checkIntSupportedRow integerGrams directData pair1993 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1993.xor, columns_query089, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1993_0119
  · exact coefficient_1993_0372
  · exact coefficient_1993_0609
  · exact coefficient_1993_0774
  · exact coefficient_1993_0827
  · exact coefficient_1993_0883
  · exact coefficient_1993_0934
  · exact coefficient_1993_1868
  · exact coefficient_1993_1993

theorem coverage_row1993 :
    checkPairCoverage directData pair1993 = true := by
  apply row_coverage_of_columns directData pair1993 columns089
    (by rw [pair_query1993.xor, columns_query089])
    ⟨8, by decide⟩
  exact pair_query1993.decode

theorem row_a043_c058 : integerRowAt 43 58 = true := by
  exact integerRowAt_of_checked 43 58 (by decide) checked_row1993

theorem coverage_a043_c058 : pairCoverageAt 43 58 = true := by
  exact pairCoverageAt_of_checked 43 58 (by decide) coverage_row1993

theorem checked_row1994 :
    checkIntSupportedRow integerGrams directData pair1994 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1994.xor, columns_query217, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1994_0184
  · exact coefficient_1994_0433
  · exact coefficient_1994_0666
  · exact coefficient_1994_0775
  · exact coefficient_1994_0830
  · exact coefficient_1994_0880
  · exact coefficient_1994_0933
  · exact coefficient_1994_1896
  · exact coefficient_1994_1994

theorem coverage_row1994 :
    checkPairCoverage directData pair1994 = true := by
  apply row_coverage_of_columns directData pair1994 columns217
    (by rw [pair_query1994.xor, columns_query217])
    ⟨8, by decide⟩
  exact pair_query1994.decode

theorem row_a043_c059 : integerRowAt 43 59 = true := by
  exact integerRowAt_of_checked 43 59 (by decide) checked_row1994

theorem coverage_a043_c059 : pairCoverageAt 43 59 = true := by
  exact pairCoverageAt_of_checked 43 59 (by decide) coverage_row1994

theorem checked_row1995 :
    checkIntSupportedRow integerGrams directData pair1995 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1995.xor, columns_query209, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1995_0248
  · exact coefficient_1995_0493
  · exact coefficient_1995_0722
  · exact coefficient_1995_0776
  · exact coefficient_1995_0829
  · exact coefficient_1995_0881
  · exact coefficient_1995_0932
  · exact coefficient_1995_1923
  · exact coefficient_1995_1995

theorem coverage_row1995 :
    checkPairCoverage directData pair1995 = true := by
  apply row_coverage_of_columns directData pair1995 columns209
    (by rw [pair_query1995.xor, columns_query209])
    ⟨8, by decide⟩
  exact pair_query1995.decode

theorem row_a043_c060 : integerRowAt 43 60 = true := by
  exact integerRowAt_of_checked 43 60 (by decide) checked_row1995

theorem coverage_a043_c060 : pairCoverageAt 43 60 = true := by
  exact pairCoverageAt_of_checked 43 60 (by decide) coverage_row1995

theorem checked_row1996 :
    checkIntSupportedRow integerGrams directData pair1996 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1996.xor, columns_query085, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1996_0052
  · exact coefficient_1996_0311
  · exact coefficient_1996_0547
  · exact coefficient_1996_0606
  · exact coefficient_1996_0664
  · exact coefficient_1996_0721
  · exact coefficient_1996_0777
  · exact coefficient_1996_1230
  · exact coefficient_1996_1525
  · exact coefficient_1996_1771
  · exact coefficient_1996_1838
  · exact coefficient_1996_1949
  · exact coefficient_1996_1968
  · exact coefficient_1996_1996

theorem coverage_row1996 :
    checkPairCoverage directData pair1996 = true := by
  apply row_coverage_of_columns directData pair1996 columns085
    (by rw [pair_query1996.xor, columns_query085])
    ⟨13, by decide⟩
  exact pair_query1996.decode

theorem row_a043_c061 : integerRowAt 43 61 = true := by
  exact integerRowAt_of_checked 43 61 (by decide) checked_row1996

theorem coverage_a043_c061 : pairCoverageAt 43 61 = true := by
  exact pairCoverageAt_of_checked 43 61 (by decide) coverage_row1996

theorem checked_row1997 :
    checkIntSupportedRow integerGrams directData pair1997 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1997.xor, columns_query021, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1997_0051
  · exact coefficient_1997_0305
  · exact coefficient_1997_0368
  · exact coefficient_1997_0430
  · exact coefficient_1997_0491
  · exact coefficient_1997_0553
  · exact coefficient_1997_0778
  · exact coefficient_1997_1184
  · exact coefficient_1997_1486
  · exact coefficient_1997_1739
  · exact coefficient_1997_1837
  · exact coefficient_1997_1943
  · exact coefficient_1997_1974
  · exact coefficient_1997_1997

theorem coverage_row1997 :
    checkPairCoverage directData pair1997 = true := by
  apply row_coverage_of_columns directData pair1997 columns021
    (by rw [pair_query1997.xor, columns_query021])
    ⟨13, by decide⟩
  exact pair_query1997.decode

theorem row_a043_c062 : integerRowAt 43 62 = true := by
  exact integerRowAt_of_checked 43 62 (by decide) checked_row1997

theorem coverage_a043_c062 : pairCoverageAt 43 62 = true := by
  exact pairCoverageAt_of_checked 43 62 (by decide) coverage_row1997

theorem checked_row1998 :
    checkIntSupportedRow integerGrams directData pair1998 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1998.xor, columns_query017, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1998_0047
  · exact coefficient_1998_0114
  · exact coefficient_1998_0180
  · exact coefficient_1998_0245
  · exact coefficient_1998_0309
  · exact coefficient_1998_0552
  · exact coefficient_1998_0779
  · exact coefficient_1998_0990
  · exact coefficient_1998_1320
  · exact coefficient_1998_1601
  · exact coefficient_1998_1833
  · exact coefficient_1998_1863
  · exact coefficient_1998_1892
  · exact coefficient_1998_1920
  · exact coefficient_1998_1947
  · exact coefficient_1998_1973
  · exact coefficient_1998_1998
  · exact coefficient_1998_2022
  · exact coefficient_1998_2045
  · exact coefficient_1998_2067

theorem coverage_row1998 :
    checkPairCoverage directData pair1998 = true := by
  apply row_coverage_of_columns directData pair1998 columns017
    (by rw [pair_query1998.xor, columns_query017])
    ⟨16, by decide⟩
  exact pair_query1998.decode

theorem row_a043_c063 : integerRowAt 43 63 = true := by
  exact integerRowAt_of_checked 43 63 (by decide) checked_row1998

theorem coverage_a043_c063 : pairCoverageAt 43 63 = true := by
  exact pairCoverageAt_of_checked 43 63 (by decide) coverage_row1998

theorem checked_row1999 :
    checkIntSupportedRow integerGrams directData pair1999 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1999.xor, columns_query083, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1999_0780
  · exact coefficient_1999_0989
  · exact coefficient_1999_1182
  · exact coefficient_1999_1227
  · exact coefficient_1999_1268
  · exact coefficient_1999_1564
  · exact coefficient_1999_1801
  · exact coefficient_1999_1999
  · exact coefficient_1999_2021

theorem coverage_row1999 :
    checkPairCoverage directData pair1999 = true := by
  apply row_coverage_of_columns directData pair1999 columns083
    (by rw [pair_query1999.xor, columns_query083])
    ⟨7, by decide⟩
  exact pair_query1999.decode

theorem row_a043_c064 : integerRowAt 43 64 = true := by
  exact integerRowAt_of_checked 43 64 (by decide) checked_row1999

theorem coverage_a043_c064 : pairCoverageAt 43 64 = true := by
  exact pairCoverageAt_of_checked 43 64 (by decide) coverage_row1999

theorem checked_row2000 :
    checkIntSupportedRow integerGrams directData pair2000 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2000.xor, columns_query115, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2000_0781
  · exact coefficient_2000_1277
  · exact coefficient_2000_1318
  · exact coefficient_2000_1483
  · exact coefficient_2000_1521
  · exact coefficient_2000_1555
  · exact coefficient_2000_1800
  · exact coefficient_2000_2000
  · exact coefficient_2000_2043

theorem coverage_row2000 :
    checkPairCoverage directData pair2000 = true := by
  apply row_coverage_of_columns directData pair2000 columns115
    (by rw [pair_query2000.xor, columns_query115])
    ⟨7, by decide⟩
  exact pair_query2000.decode

theorem row_a043_c065 : integerRowAt 43 65 = true := by
  exact integerRowAt_of_checked 43 65 (by decide) checked_row2000

theorem coverage_a043_c065 : pairCoverageAt 43 65 = true := by
  exact pairCoverageAt_of_checked 43 65 (by decide) coverage_row2000

theorem checked_row2001 :
    checkIntSupportedRow integerGrams directData pair2001 = true := by
  unfold checkIntSupportedRow
  rw [pair_query2001.xor, columns_query113, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_2001_0782
  · exact coefficient_2001_1276
  · exact coefficient_2001_1562
  · exact coefficient_2001_1598
  · exact coefficient_2001_1735
  · exact coefficient_2001_1766
  · exact coefficient_2001_1793
  · exact coefficient_2001_2001
  · exact coefficient_2001_2064

theorem coverage_row2001 :
    checkPairCoverage directData pair2001 = true := by
  apply row_coverage_of_columns directData pair2001 columns113
    (by rw [pair_query2001.xor, columns_query113])
    ⟨7, by decide⟩
  exact pair_query2001.decode

theorem row_a043_c066 : integerRowAt 43 66 = true := by
  exact integerRowAt_of_checked 43 66 (by decide) checked_row2001

theorem coverage_a043_c066 : pairCoverageAt 43 66 = true := by
  exact pairCoverageAt_of_checked 43 66 (by decide) coverage_row2001

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
