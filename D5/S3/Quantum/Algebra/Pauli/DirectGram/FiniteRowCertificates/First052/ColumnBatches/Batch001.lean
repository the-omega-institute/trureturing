/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch001.coefficient_2160_0746
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2160_0746 :
    rowColumnCheck integerGrams directData pair2160 746 = true :=
  row_decoded_column integerGrams directData pair2160 pair0746 746 pair_query0746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair0746 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2160 pair0746 52 54 12 20 0 0 0 0 0 pair_query2160.permutations pair_query0746.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2160 pair0746 2160 746 70 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2160 pair_query0746 holo_map070 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    12 20 54 21 2 18 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 20 12 54 83 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3504 ordered_query0858 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 12 20 52 83 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3630 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 12 52 21 2 14 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3638 ordered_query0856 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_2160_1300 :
    rowColumnCheck integerGrams directData pair2160 1300 = true :=
  row_decoded_column integerGrams directData pair2160 pair1300 1300 pair_query1300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair1300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2160 pair1300 52 54 23 35 0 0 0 0 0 pair_query2160.permutations pair_query1300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2160 pair1300 2160 1300 70 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2160 pair_query1300 holo_map070 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    23 35 54 119 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3507 ordered_query2399 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 35 23 54 49 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3519 ordered_query1595 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 23 35 52 49 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3641 ordered_query2397
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 35 23 52 119 3 12 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3653 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2160_1467 :
    rowColumnCheck integerGrams directData pair2160 1467 = true :=
  row_decoded_column integerGrams directData pair2160 pair1467 1467 pair_query1467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair1467 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2160
    pair1467 52 54 27 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2160.permutations pair_query1467.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2160 pair1467 2160 1467 70 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2160 pair_query1467 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 27 36 54 115 3 9 6 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3511 ordered_query2466 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 36 27 54 53 3 9 5 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3520 ordered_query1863 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 27 36 52 53 3 13 4 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3645
    ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 36 27 52 115 3 12 4
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3654 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2160_1500 :
    rowColumnCheck integerGrams directData pair2160 1500 = true :=
  row_decoded_column integerGrams directData pair2160 pair1500 1500 pair_query1500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair1500 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2160 pair1500 52 54 28 30 0 0 0 0 0 pair_query2160.permutations pair_query1500.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2160 pair1500 2160 1500 70 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2160 pair_query1500 holo_map070 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    28 30 54 51 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3512 ordered_query2064 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 30 28 54 117 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3514 ordered_query1930 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 28 30 52 117 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3646 ordered_query2062
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 30 28 52 51 2 18 6 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3648 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )) scalar065_10)

theorem coefficient_2160_1542 :
    rowColumnCheck integerGrams directData pair2160 1542 = true :=
  row_decoded_column integerGrams directData pair2160 pair1542 1542 pair_query1542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair1542 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2160 pair1542 52 54 29 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2160.permutations
    pair_query1542.permutations (row_hnum_of_cached_queries integerGrams directData pair2160 pair1542 2160 1542 70 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2160
    pair_query1542 holo_map070 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 34 54 55 3 9 6 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3513 ordered_query2332 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    34 29 54 113 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3518 ordered_query1997 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 29 34 52 113 3 13 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3647 ordered_query2330 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 34 29 52 55 3 12 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3652 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) )) scalar063_02)

theorem coefficient_2160_1955 :
    rowColumnCheck integerGrams directData pair2160 1955 = true :=
  row_decoded_column integerGrams directData pair2160 pair1955 1955 pair_query1955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair1955 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2160 pair1955 52 54 42 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2160.permutations
    pair_query1955.permutations (row_hnum_of_cached_queries integerGrams directData pair2160 pair1955 2160 1955 70 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2160
    pair_query1955 holo_map070 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 44 54 16 1 25 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3526 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1037 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 44 42 54 86 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3528 ordered_query2868
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 42 44 52 86 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3660 ordered_query3000 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 42 52 16 1 27 35 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3662 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1115 (by decide +kernel) )) scalar063_00)

theorem coefficient_2160_2160 :
    rowColumnCheck integerGrams directData pair2160 2160 = true :=
  row_decoded_column integerGrams directData pair2160 pair2160 2160 pair_query2160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair2160 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2160
    pair2160 52 54 52 54 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2160.permutations pair_query2160.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2160 pair2160 2160 2160 70 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2160 pair_query2160 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 54 54 0 0 52 54 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54
    52 54 70 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3538 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 54 52 70 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3670
    ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 52 52 0 0 54 52 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3672 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3670 (by decide +kernel) )) scalar063_06)

theorem coefficient_2160_2265 :
    rowColumnCheck integerGrams directData pair2160 2265 = true :=
  row_decoded_column integerGrams directData pair2160 pair2265 2265 pair_query2265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair2265 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2160 pair2265 52 54 62 64 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2160.permutations
    pair_query2265.permutations (row_hnum_of_cached_queries integerGrams directData pair2160 pair2265 2160 2265 70 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2160
    pair_query2265 holo_map070 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 64 54 1 1 25 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3546 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1037 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 64 62 54 71 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3548 ordered_query4208 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 62 64 52 71 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3680 ordered_query4340 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    64 62 52 1 1 27 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3682 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1115 (by decide +kernel) )) scalar063_00)

theorem coefficient_2161_0028 :
    rowColumnCheck integerGrams directData pair2161 28 = true :=
  row_decoded_column integerGrams directData pair2161 pair0028 28 pair_query0028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair0028 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2161 pair0028 52 55 0 28 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2161.permutations
    pair_query0028.permutations (row_hnum_of_cached_queries integerGrams directData pair2161 pair0028 2161 28 102 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2161
    pair_query0028 holo_map102 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 28 55 85 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3484 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    28 0 55 51 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3512 ordered_query0055 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 0 28 52 51 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3685 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 28 0 52 85 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3713 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_2161_0287 :
    rowColumnCheck integerGrams directData pair2161 287 = true :=
  row_decoded_column integerGrams directData pair2161 pair0287 287 pair_query0287.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair0287 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2161 pair0287 52 55 4 29 0 0 0 0 0 pair_query2161.permutations pair_query0287.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2161 pair0287 2161 287 102 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2161 pair_query0287 holo_map102 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    4 29 55 81 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 29 4 55 55 3 9 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3513 ordered_query0323 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 4 29 52 55 3 11 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3689 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 4 52 81 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3714 ordered_query0320 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_2161_0523 :
    rowColumnCheck integerGrams directData pair2161 523 = true :=
  row_decoded_column integerGrams directData pair2161 pair0523 523 pair_query0523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair0523 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2161 pair0523 52 55 8 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2161.permutations
    pair_query0523.permutations (row_hnum_of_cached_queries integerGrams directData pair2161 pair0523 2161 523 102 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2161
    pair_query0523 holo_map102 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 23 55 17 1 15 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3492 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0608 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 23 8 55 119 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3507 ordered_query0591 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 8 23 52 119 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3693 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    23 8 52 17 1 18 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3708 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0725 (by decide +kernel) )) scalar063_03)

theorem coefficient_2161_0582 :
    rowColumnCheck integerGrams directData pair2161 582 = true :=
  row_decoded_column integerGrams directData pair2161 pair0582 582 pair_query0582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair0582 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2161 pair0582 52 55 9 24 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2161.permutations
    pair_query0582.permutations (row_hnum_of_cached_queries integerGrams directData pair2161 pair0582 2161 582 102 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2161
    pair_query0582 holo_map102 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 24 55 25 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3493 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    24 9 55 127 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3508 ordered_query0658 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 9 24 52 127 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3694
    ordered_query1660 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 9 52 25 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3709 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2161_0640 :
    rowColumnCheck integerGrams directData pair2161 640 = true :=
  row_decoded_column integerGrams directData pair2161 pair0640 640 pair_query0640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair0640 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2161 pair0640 52 55 10 25 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2161.permutations
    pair_query0640.permutations (row_hnum_of_cached_queries integerGrams directData pair2161 pair0640 2161 640 102 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2161
    pair_query0640 holo_map102 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 25 55 153 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3494 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    25 10 55 255 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3509 ordered_query0725 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 10 25 52 255 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3695
    ordered_query1727 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 10 52 153 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3710 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2161_0697 :
    rowColumnCheck integerGrams directData pair2161 697 = true :=
  row_decoded_column integerGrams directData pair2161 pair0697 697 pair_query0697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair0697 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2161 pair0697 52 55 11 26 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2161.permutations
    pair_query0697.permutations (row_hnum_of_cached_queries integerGrams directData pair2161 pair0697 2161 697 102 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2161
    pair_query0697 holo_map102 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 26 55 145 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3495 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    26 11 55 247 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3510 ordered_query0792 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 11 26 52 247 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3696
    ordered_query1794 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 11 52 145 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3711 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2161_0753 :
    rowColumnCheck integerGrams directData pair2161 753 = true :=
  row_decoded_column integerGrams directData pair2161 pair0753 753 pair_query0753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair0753 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2161 pair0753 52 55 12 27 0 0 0 0 0 pair_query2161.permutations pair_query0753.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2161 pair0753 2161 753 102 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2161 pair_query0753 holo_map102 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    12 27 55 21 2 18 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 27 12 55 115 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3511 ordered_query0859 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 12 27 52 115 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3697 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 12 52 21 2 15 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3712 ordered_query0856 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_2161_0971 :
    rowColumnCheck integerGrams directData pair2161 971 = true :=
  row_decoded_column integerGrams directData pair2161 pair0971 971 pair_query0971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair0971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2161 pair0971 52 55 16 35 0 0 0 0 0 pair_query2161.permutations pair_query0971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2161 pair0971 2161 971 102 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2161 pair_query0971 holo_map102 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 16 35 55 87 3 8 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query2400 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 35 16 55 49 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3519 ordered_query1127 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 16 35 52 49 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3701 ordered_query2397
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 35 16 52 87 3 12 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3720 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2161_1166 :
    rowColumnCheck integerGrams directData pair2161 1166 = true :=
  row_decoded_column integerGrams directData pair2161 pair1166 1166 pair_query1166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair1166 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2161 pair1166 52 55 20 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2161.permutations
    pair_query1166.permutations (row_hnum_of_cached_queries integerGrams directData pair2161 pair1166 2161 1166 102 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2161
    pair_query1166 holo_map102 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 36 55 83 3 9 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3504 ordered_query2467 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    36 20 55 53 3 9 6 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3520 ordered_query1395 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 20 36 52 53 3 12 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3705 ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 36 20 52 83 3 12 4 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3721 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) )) scalar063_02)

theorem coefficient_2161_1206 :
    rowColumnCheck integerGrams directData pair2161 1206 = true :=
  row_decoded_column integerGrams directData pair2161 pair1206 1206 pair_query1206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair1206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2161 pair1206 52 55 21 30 0 0 0 0 0 pair_query2161.permutations pair_query1206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2161 pair1206 2161 1206 102 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2161 pair_query1206 holo_map102 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 21 30 55 19 2 15 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3505 ordered_query2065 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 30 21 55 117 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3514 ordered_query1462 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 21 30 52 117 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3706 ordered_query2062
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 30 21 52 19 2 18 6 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3715 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )) scalar065_10)

theorem coefficient_2161_1255 :
    rowColumnCheck integerGrams directData pair2161 1255 = true :=
  row_decoded_column integerGrams directData pair2161 pair1255 1255 pair_query1255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair1255 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2161
    pair1255 52 55 22 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2161.permutations pair_query1255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2161 pair1255 2161 1255 102 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2161 pair_query1255 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 34 55 23 3 9 6 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3506 ordered_query2333 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 34 22 55 113 3 9 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3518 ordered_query1529 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 22 34 52 113 3 12 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3707
    ordered_query2330 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 34 22 52 23 3 12 4 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3719 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2161_1956 :
    rowColumnCheck integerGrams directData pair2161 1956 = true :=
  row_decoded_column integerGrams directData pair2161 pair1956 1956 pair_query1956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair1956 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2161 pair1956 52 55 42 45 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2161.permutations
    pair_query1956.permutations (row_hnum_of_cached_queries integerGrams directData pair2161 pair1956 2161 1956 102 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2161
    pair_query1956 holo_map102 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 45 55 16 1 25 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3526 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1038 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 45 42 55 118 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3529 ordered_query2869
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 42 45 52 118 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3727 ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 42 52 16 1 28 35 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3730 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1155 (by decide +kernel) )) scalar063_00)

theorem coefficient_2161_2161 :
    rowColumnCheck integerGrams directData pair2161 2161 = true :=
  row_decoded_column integerGrams directData pair2161 pair2161 2161 pair_query2161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair2161 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2161
    pair2161 52 55 52 55 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2161.permutations pair_query2161.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2161 pair2161 2161 2161 102 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2161 pair_query2161 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 55 55 0 0 52 55 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3539 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55
    52 55 102 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3539 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 55 52 102 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3737
    ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 52 52 0 0 55 52 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3740 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3737 (by decide +kernel) )) scalar063_06)

theorem coefficient_2161_2266 :
    rowColumnCheck integerGrams directData pair2161 2266 = true :=
  row_decoded_column integerGrams directData pair2161 pair2266 2266 pair_query2266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2161 pair2266 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2161 pair2266 52 55 62 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2161.permutations
    pair_query2266.permutations (row_hnum_of_cached_queries integerGrams directData pair2161 pair2266 2161 2266 102 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2161
    pair_query2266 holo_map102 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 65 55 1 1 25 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3546 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1038 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 65 62 55 103 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3549 ordered_query4209 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 62 65 52 103 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3747 ordered_query4407 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    65 62 52 1 1 28 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3750 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1155 (by decide +kernel) )) scalar063_00)

theorem coefficient_2162_0035 :
    rowColumnCheck integerGrams directData pair2162 35 = true :=
  row_decoded_column integerGrams directData pair2162 pair0035 35 pair_query0035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair0035 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2162 pair0035 52 56 0 35 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2162.permutations
    pair_query0035.permutations (row_hnum_of_cached_queries integerGrams directData pair2162 pair0035 2162 35 100 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2162
    pair_query0035 holo_map100 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 35 56 85 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3484 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    35 0 56 49 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3519 ordered_query0056 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 0 35 52 49 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3752 ordered_query2397 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 35 0 52 85 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3787 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_2162_0294 :
    rowColumnCheck integerGrams directData pair2162 294 = true :=
  row_decoded_column integerGrams directData pair2162 pair0294 294 pair_query0294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair0294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2162 pair0294 52 56 4 36 0 0 0 0 0 pair_query2162.permutations pair_query0294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2162 pair0294 2162 294 100 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2162 pair_query0294 holo_map100 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    4 36 56 81 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 36 4 56 53 3 9 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3520 ordered_query0324 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 4 36 52 53 3 11 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3756 ordered_query2464
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 4 52 81 2 16 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3788 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_2162_0530 :
    rowColumnCheck integerGrams directData pair2162 530 = true :=
  row_decoded_column integerGrams directData pair2162 pair0530 530 pair_query0530.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair0530 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2162 pair0530 52 56 8 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2162.permutations
    pair_query0530.permutations (row_hnum_of_cached_queries integerGrams directData pair2162 pair0530 2162 530 100 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2162
    pair_query0530 holo_map100 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 30 56 17 1 15 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3492 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0609 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 30 8 56 117 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3514 ordered_query0592 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 8 30 52 117 3 11 1 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3760 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 30 8 52 17 1 19 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3782 ordered_query0588 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0765 (by decide +kernel) )) scalar063_03)

theorem coefficient_2162_0589 :
    rowColumnCheck integerGrams directData pair2162 589 = true :=
  row_decoded_column integerGrams directData pair2162 pair0589 589 pair_query0589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair0589 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2162 pair0589 52 56 9 31 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2162.permutations
    pair_query0589.permutations (row_hnum_of_cached_queries integerGrams directData pair2162 pair0589 2162 589 100 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2162
    pair_query0589 holo_map100 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 31 56 25 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3493 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    31 9 56 125 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3515 ordered_query0659 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 9 31 52 125 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3761
    ordered_query2129 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 9 52 25 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3783 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2162_0647 :
    rowColumnCheck integerGrams directData pair2162 647 = true :=
  row_decoded_column integerGrams directData pair2162 pair0647 647 pair_query0647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair0647 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2162 pair0647 52 56 10 32 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2162.permutations
    pair_query0647.permutations (row_hnum_of_cached_queries integerGrams directData pair2162 pair0647 2162 647 100 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2162
    pair_query0647 holo_map100 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 32 56 153 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3494 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    32 10 56 253 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3516 ordered_query0726 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 10 32 52 253 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3762
    ordered_query2196 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 10 52 153 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3784 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2162_0704 :
    rowColumnCheck integerGrams directData pair2162 704 = true :=
  row_decoded_column integerGrams directData pair2162 pair0704 704 pair_query0704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair0704 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2162 pair0704 52 56 11 33 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2162.permutations
    pair_query0704.permutations (row_hnum_of_cached_queries integerGrams directData pair2162 pair0704 2162 704 100 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2162
    pair_query0704 holo_map100 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 33 56 145 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3495 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    33 11 56 245 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3517 ordered_query0793 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 11 33 52 245 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3763
    ordered_query2263 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 11 52 145 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3785 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2162_0760 :
    rowColumnCheck integerGrams directData pair2162 760 = true :=
  row_decoded_column integerGrams directData pair2162 pair0760 760 pair_query0760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair0760 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2162 pair0760 52 56 12 34 0 0 0 0 0 pair_query2162.permutations pair_query0760.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2162 pair0760 2162 760 100 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2162 pair_query0760 holo_map100 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    12 34 56 21 2 18 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 34 12 56 113 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3518 ordered_query0860 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 12 34 52 113 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3764 ordered_query2330
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 12 52 21 2 16 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3786 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_2162_0964 :
    rowColumnCheck integerGrams directData pair2162 964 = true :=
  row_decoded_column integerGrams directData pair2162 pair0964 964 pair_query0964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair0964 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2162 pair0964 52 56 16 28 0 0 0 0 0 pair_query2162.permutations pair_query0964.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2162 pair0964 2162 964 100 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2162 pair_query0964 holo_map100 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 16 28 56 87 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query1932 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 28 16 56 51 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3512 ordered_query1128 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 16 28 52 51 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3768 ordered_query1928
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 28 16 52 87 3 13 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3780 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_2162_1159 :
    rowColumnCheck integerGrams directData pair2162 1159 = true :=
  row_decoded_column integerGrams directData pair2162 pair1159 1159 pair_query1159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair1159 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2162
    pair1159 52 56 20 29 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2162.permutations pair_query1159.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2162 pair1159 2162 1159 100 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2162 pair_query1159 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 29 56 83 3 9 5 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3504 ordered_query1999 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 20 56 55 3 9 5 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3513 ordered_query1396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 20 29 52 55 3 13 4 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3772 ordered_query1995
    mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 29 20 52 83 3 13 4 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3781 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) )) scalar063_01)

theorem coefficient_2162_1199 :
    rowColumnCheck integerGrams directData pair2162 1199 = true :=
  row_decoded_column integerGrams directData pair2162 pair1199 1199 pair_query1199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair1199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2162 pair1199 52 56 21 23 0 0 0 0 0 pair_query2162.permutations pair_query1199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2162 pair1199 2162 1199 100 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2162 pair_query1199 holo_map100 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 21 23 56 19 2 15 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3505 ordered_query1597 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 23 21 56 119 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3507 ordered_query1463 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 21 23 52 119 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3773 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 23 21 52 19 2 19 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3775 ordered_query1459
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )) scalar065_10)

theorem coefficient_2162_1248 :
    rowColumnCheck integerGrams directData pair2162 1248 = true :=
  row_decoded_column integerGrams directData pair2162 pair1248 1248 pair_query1248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair1248 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2162 pair1248 52 56 22 27 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2162.permutations
    pair_query1248.permutations (row_hnum_of_cached_queries integerGrams directData pair2162 pair1248 2162 1248 100 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2162
    pair_query1248 holo_map100 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 27 56 23 3 9 5 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3506 ordered_query1865 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    27 22 56 115 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3511 ordered_query1530 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 22 27 52 115 3 13 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3774 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    27 22 52 23 3 13 4 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3779 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0238 (by decide +kernel) )) scalar063_02)

theorem coefficient_2162_1957 :
    rowColumnCheck integerGrams directData pair2162 1957 = true :=
  row_decoded_column integerGrams directData pair2162 pair1957 1957 pair_query1957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair1957 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2162 pair1957 52 56 42 46 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2162.permutations
    pair_query1957.permutations (row_hnum_of_cached_queries integerGrams directData pair2162 pair1957 2162 1957 100 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2162
    pair_query1957 holo_map100 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 46 56 16 1 25 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3526 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1039 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 46 42 56 116 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3530 ordered_query2870
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 42 46 52 116 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3794 ordered_query3134 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 42 52 16 1 29 35 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3798 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1195 (by decide +kernel) )) scalar063_00)

theorem coefficient_2162_2162 :
    rowColumnCheck integerGrams directData pair2162 2162 = true :=
  row_decoded_column integerGrams directData pair2162 pair2162 2162 pair_query2162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair2162 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2162
    pair2162 52 56 52 56 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2162.permutations pair_query2162.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2162 pair2162 2162 2162 100 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2162 pair_query2162 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 56 56 0 0 52 56 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3540 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 56
    52 56 100 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3540 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 52 56 52 100 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3804 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 56 52 52 0 0 56 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3808 ordered_query3536 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3804 (by decide +kernel) )) scalar063_06)

theorem coefficient_2162_2267 :
    rowColumnCheck integerGrams directData pair2162 2267 = true :=
  row_decoded_column integerGrams directData pair2162 pair2267 2267 pair_query2267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2162 pair2267 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2162 pair2267 52 56 62 66 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2162.permutations
    pair_query2267.permutations (row_hnum_of_cached_queries integerGrams directData pair2162 pair2267 2162 2267 100 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2162
    pair_query2267 holo_map100 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 66 56 1 1 25 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3546 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1039 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 66 62 56 101 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3550 ordered_query4210 First066Data.first066_mixed_map101
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 62 66 52 101 3 15 17 18 1 1 (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3814 ordered_query4474 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 66 62 52 1 1 29 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3818 ordered_query4206
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1195 (by decide +kernel) )) scalar063_00)

theorem coefficient_2163_0042 :
    rowColumnCheck integerGrams directData pair2163 42 = true :=
  row_decoded_column integerGrams directData pair2163 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair0042 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair0042 52 57 0 42 0 0 0 0 0 pair_query2163.permutations pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair0042 2163 42 69 2 11 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0
    42 57 85 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3484 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 0 57 16 1 25 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 42 52 16 1 10 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3819 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 0 52 85 2 24 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3861 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_0301 :
    rowColumnCheck integerGrams directData pair2163 301 = true :=
  row_decoded_column integerGrams directData pair2163 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair0301 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163
    pair0301 52 57 4 43 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query2163.permutations pair_query0301.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2163 pair0301 2163 301 69 2 11 8 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query2163 pair_query0301 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 43 57 81 2 18 21 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
    ordered_query3488 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 4 57 20 2 22 1 28 (-1)
    1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3527 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 43 52 20 2 10 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3823
    ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 4 52 81 2 24 9 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3862 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681
    (by decide +kernel) )) scalar056_08)

theorem coefficient_2163_0537 :
    rowColumnCheck integerGrams directData pair2163 537 = true :=
  row_decoded_column integerGrams directData pair2163 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair0537 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair0537 52 57 8 37 0 0 0 0 0 pair_query2163.permutations pair_query0537.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair0537 2163 537 69 2 11 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query0537 holo_map069 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8
    37 57 17 1 15 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0620 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 37 8 57 84 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 37 52 84 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3827 ordered_query2531
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 8 52 17 1 30 5 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3856 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1205 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_0596 :
    rowColumnCheck integerGrams directData pair2163 596 = true :=
  row_decoded_column integerGrams directData pair2163 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair0596 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair0596 52 57 9 38 0 0 0 0 0 pair_query2163.permutations pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair0596 2163 596 69 2 11 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9
    38 57 25 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3493 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 38 9 57 92 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3522 ordered_query0660 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 9 38 52 92 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3828 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 9 52 25 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3857 ordered_query0655 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_0654 :
    rowColumnCheck integerGrams directData pair2163 654 = true :=
  row_decoded_column integerGrams directData pair2163 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair0654 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair0654 52 57 10 39 0 0 0 0 0 pair_query2163.permutations pair_query0654.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair0654 2163 654 69 2 11 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query0654 holo_map069 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10
    39 57 153 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3494 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 39 10 57 220 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3523 ordered_query0727 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 10 39 52 220 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3829 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 10 52 153 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3858 ordered_query0722
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_0711 :
    rowColumnCheck integerGrams directData pair2163 711 = true :=
  row_decoded_column integerGrams directData pair2163 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair0711 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair0711 52 57 11 40 0 0 0 0 0 pair_query2163.permutations pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair0711 2163 711 69 2 11 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11
    40 57 145 2 12 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3495 ordered_query2737 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 40 11 57 212 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3524 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 11 40 52 212 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3830 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 40 11 52 145 2 24 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3859 ordered_query0789
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_0767 :
    rowColumnCheck integerGrams directData pair2163 767 = true :=
  row_decoded_column integerGrams directData pair2163 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair0767 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2163 pair0767 52 57 12 41 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query2163.permutations
    pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData pair2163 pair0767 2163 767 69 2 11 9 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query2163
    pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 41 57 21 2 18 21 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3496 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    41 12 57 80 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3525 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 41 52 80 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3831 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 41 12 52 21 2 24 9 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3860 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0681 (by decide +kernel) )) scalar056_03)

theorem coefficient_2163_1220 :
    rowColumnCheck integerGrams directData pair2163 1220 = true :=
  row_decoded_column integerGrams directData pair2163 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair1220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair1220 52 57 21 44 0 0 0 0 0 pair_query2163.permutations pair_query1220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair1220 2163 1220 69 2 11 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query1220 holo_map069 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    21 44 57 19 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3505 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 44 21 57 86 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3528 ordered_query1464 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 21 44 52 86 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3840 ordered_query3000
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 44 21 52 19 2 24 6 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3863 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_1515 :
    rowColumnCheck integerGrams directData pair2163 1515 = true :=
  row_decoded_column integerGrams directData pair2163 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair1515 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair1515 52 57 28 45 0 0 0 0 0 pair_query2163.permutations pair_query1515.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair1515 2163 1515 69 2 11 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query1515 holo_map069 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    28 45 57 51 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3512 ordered_query3072 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 45 28 57 118 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3529 ordered_query1933 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 28 45 52 118 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3847 ordered_query3067
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 45 28 52 51 2 24 6 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3864 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_1761 :
    rowColumnCheck integerGrams directData pair2163 1761 = true :=
  row_decoded_column integerGrams directData pair2163 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair1761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair1761 52 57 35 46 0 0 0 0 0 pair_query2163.permutations pair_query1761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair1761 2163 1761 69 2 11 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query1761 holo_map069 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    35 46 57 49 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3519 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 46 35 57 116 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3530 ordered_query2402 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 35 46 52 116 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3854 ordered_query3134
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 46 35 52 49 2 24 6 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3865 ordered_query2397 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_2083 :
    rowColumnCheck integerGrams directData pair2163 2083 = true :=
  row_decoded_column integerGrams directData pair2163 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair2083 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2163 pair2083 52 57 47 62 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query2163.permutations
    pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData pair2163 pair2083 2163 2083 69 2 11 10 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query2163 pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 62 57 68 1 18 19 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3531 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0739 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 62 47 57 1 1 25 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3546 ordered_query3206
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 62 52 1 1 30 35 40 1 1
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3866 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 47 52 68 1 9 8 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3881
    ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0368 (by decide +kernel) )) scalar056_09)

theorem coefficient_2163_2154 :
    rowColumnCheck integerGrams directData pair2163 2154 = true :=
  row_decoded_column integerGrams directData pair2163 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair2154 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair2154 52 57 51 63 0 0 0 0 0 pair_query2163.permutations pair_query2154.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair2154 2163 2154 69 2 11 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query2154 holo_map069 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 51 63 57 64 1 28 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1139 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 63 51 57 5 2 22 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3547 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 63 52 5 2 24 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3870 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 51 52 64 1 9 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3882 ordered_query3469 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0398 (by decide +kernel) )) scalar065_10)

theorem coefficient_2163_2163 :
    rowColumnCheck integerGrams directData pair2163 2163 = true :=
  row_decoded_column integerGrams directData pair2163 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair2163 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2163 pair2163 52 57 52 57 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query2163.permutations
    pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData pair2163 pair2163 2163 2163 69 2 11 11 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query2163
    pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 57 57 0 0 52 57 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query3536 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3541 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 57 52 57 69 2 21 21 28 1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3541 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 57 52 69 2 24 24 28 1 1 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query3871 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 52 52 0 0 57 52 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3876 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3871 (by decide +kernel) )) scalar056_14)

theorem coefficient_2163_2181 :
    rowColumnCheck integerGrams directData pair2163 2181 = true :=
  row_decoded_column integerGrams directData pair2163 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2163 pair2181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2163 pair2181 52 57 53 61 0 0 0 0 0 pair_query2163.permutations pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2163 pair2181 2163 2181 69 2 11 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2163 pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    52 53 61 57 4 1 28 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1139 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 61 53 57 65 2 22 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3545 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 53 61 52 65 2 24 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3872 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 53 52 4 1 9 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3880 ordered_query3603 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0398 (by decide +kernel) )) scalar065_10)

theorem coefficient_2164_0108 :
    rowColumnCheck integerGrams directData pair2164 108 = true :=
  row_decoded_column integerGrams directData pair2164 pair0108 108 pair_query0108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair0108 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2164 pair0108 52 58 1 42 0 0 0 0 0 pair_query2164.permutations pair_query0108.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2164 pair0108 2164 108 77 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2164 pair_query0108 holo_map077 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 42
    58 93 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query2872 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 1 58 16 1 25 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query0125 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 42 52 16 1 11 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3887 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0475 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 42 1 52 93 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3928 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_2164_0363 :
    rowColumnCheck integerGrams directData pair2164 363 = true :=
  row_decoded_column integerGrams directData pair2164 pair0363 363 pair_query0363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair0363 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2164
    pair0363 52 58 5 43 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2164.permutations pair_query0363.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2164 pair0363 2164 363 77 3 8 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2164 pair_query0363 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 43 58 89 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3489 ordered_query2939 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 5 58 20 2 22 2 28 (-1)
    1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3527 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 43 52 20 2 11 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3891
    ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 43 5 52 89 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3929 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2164_0538 :
    rowColumnCheck integerGrams directData pair2164 538 = true :=
  row_decoded_column integerGrams directData pair2164 pair0538 538 pair_query0538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair0538 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2164 pair0538 52 58 8 38 0 0 0 0 0 pair_query2164.permutations pair_query0538.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2164 pair0538 2164 538 77 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2164 pair_query0538 holo_map077 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 38
    58 17 1 15 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0621 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 38 8 58 92 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3522 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 8 38 52 92 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3894 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 8 52 17 1 31 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3924 ordered_query0588
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1245 (by decide +kernel) )) scalar065_10)

theorem coefficient_2164_0595 :
    rowColumnCheck integerGrams directData pair2164 595 = true :=
  row_decoded_column integerGrams directData pair2164 pair0595 595 pair_query0595.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair0595 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2164 pair0595 52 58 9 37 0 0 0 0 0 pair_query2164.permutations pair_query0595.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2164 pair0595 2164 595 77 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2164 pair_query0595 holo_map077 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 37
    58 25 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3493 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 37 9 58 84 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 37 52 84 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3895 ordered_query2531
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 9 52 25 2 25 3 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3923 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_2164_0655 :
    rowColumnCheck integerGrams directData pair2164 655 = true :=
  row_decoded_column integerGrams directData pair2164 pair0655 655 pair_query0655.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair0655 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2164
    pair0655 52 58 10 40 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2164.permutations pair_query0655.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2164 pair0655 2164 655 77 3 8 3 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2164 pair_query0655 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 40 58 153 2 12 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3494 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 10 58 212 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3524 ordered_query0728 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 40 52 212 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3896 ordered_query2732
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 40 10 52 153 2 26 3 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3926 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) )) scalar056_06)

theorem coefficient_2164_0710 :
    rowColumnCheck integerGrams directData pair2164 710 = true :=
  row_decoded_column integerGrams directData pair2164 pair0710 710 pair_query0710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair0710 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2164 pair0710 52 58 11 39 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2164.permutations
    pair_query0710.permutations (row_hnum_of_cached_queries integerGrams directData pair2164 pair0710 2164 710 77 3 8 4 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2164
    pair_query0710 holo_map077 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 39 58 145 2 12 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3495 ordered_query2671 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    39 11 58 220 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3523 ordered_query0795 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 11 39 52 220 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3897 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    39 11 52 145 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3925 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0759 (by decide +kernel) )) scalar056_02)

theorem coefficient_2164_0821 :
    rowColumnCheck integerGrams directData pair2164 821 = true :=
  row_decoded_column integerGrams directData pair2164 pair0821 821 pair_query0821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair0821 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2164 pair0821 52 58 13 41 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2164.permutations
    pair_query0821.permutations (row_hnum_of_cached_queries integerGrams directData pair2164 pair0821 2164 821 77 3 8 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2164
    pair_query0821 holo_map077 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 41 58 29 3 12 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3497 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    41 13 58 80 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3525 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 41 52 80 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3899 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 41 13 52 29 3 16 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3927 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_2164_2102 :
    rowColumnCheck integerGrams directData pair2164 2102 = true :=
  row_decoded_column integerGrams directData pair2164 pair2102 2102 pair_query2102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair2102 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2164
    pair2102 52 58 48 62 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2164.permutations pair_query2102.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2164 pair2102 2164 2102 77 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2164 pair_query2102 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 62 58 76 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3532 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 48 58 1 1 25 21 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3546 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 62 52 1 1 31 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3934
    ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 48 52 76 2 7 6 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3948 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0202
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2164_2164 :
    rowColumnCheck integerGrams directData pair2164 2164 = true :=
  row_decoded_column integerGrams directData pair2164 pair2164 2164 pair_query2164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2164 pair2164 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2164
    pair2164 52 58 52 58 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2164.permutations pair_query2164.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2164 pair2164 2164 2164 77 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2164 pair_query2164 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 58 58 0 0 52 58 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 58
    52 58 77 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3542 ordered_query3542 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 52 58 52 77 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3938
    ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 52 52 0 0 58 52 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3944 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3938 (by decide +kernel) )) scalar056_13)

theorem coefficient_2165_0173 :
    rowColumnCheck integerGrams directData pair2165 173 = true :=
  row_decoded_column integerGrams directData pair2165 pair0173 173 pair_query0173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair0173 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2165 pair0173 52 59 2 42 0 0 0 0 0 pair_query2165.permutations pair_query0173.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2165 pair0173 2165 173 205 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2165 pair_query0173 holo_map205 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2
    42 59 221 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3486 ordered_query2873 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 2 59 16 1 25 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query0193 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 42 52 16 1 12 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3955 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 42 2 52 221 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3995 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_2165_0424 :
    rowColumnCheck integerGrams directData pair2165 424 = true :=
  row_decoded_column integerGrams directData pair2165 pair0424 424 pair_query0424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair0424 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2165
    pair0424 52 59 6 43 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2165.permutations pair_query0424.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2165 pair0424 2165 424 205 3 8 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2165 pair_query0424 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 43 59 217 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3490 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 6 59 20 2 22 3 28 (-1)
    1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3527 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 43 52 20 2 12 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3959
    ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 6 52 217 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3996 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2165_0539 :
    rowColumnCheck integerGrams directData pair2165 539 = true :=
  row_decoded_column integerGrams directData pair2165 pair0539 539 pair_query0539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair0539 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2165 pair0539 52 59 8 39 0 0 0 0 0 pair_query2165.permutations pair_query0539.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2165 pair0539 2165 539 205 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2165 pair_query0539 holo_map205 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8
    39 59 17 1 15 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0622 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 39 8 59 220 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3523 ordered_query0595 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 8 39 52 220 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3961 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 8 52 17 1 32 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3992 ordered_query0588
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1285 (by decide +kernel) )) scalar065_10)

theorem coefficient_2165_0598 :
    rowColumnCheck integerGrams directData pair2165 598 = true :=
  row_decoded_column integerGrams directData pair2165 pair0598 598 pair_query0598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair0598 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2165 pair0598 52 59 9 40 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2165.permutations
    pair_query0598.permutations (row_hnum_of_cached_queries integerGrams directData pair2165 pair0598 2165 598 205 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2165
    pair_query0598 holo_map205 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 40 59 25 2 12 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3493 ordered_query2739 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    40 9 59 212 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3524 ordered_query0662 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 9 40 52 212 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3962 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    40 9 52 25 2 26 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3993 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0731 (by decide +kernel) )) scalar056_02)

theorem coefficient_2165_0652 :
    rowColumnCheck integerGrams directData pair2165 652 = true :=
  row_decoded_column integerGrams directData pair2165 pair0652 652 pair_query0652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair0652 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2165 pair0652 52 59 10 37 0 0 0 0 0 pair_query2165.permutations pair_query0652.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2165 pair0652 2165 652 205 3 8 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2165 pair_query0652 holo_map205 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10
    37 59 153 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3494 ordered_query2538 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 37 10 59 84 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query0729 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 37 52 84 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3963 ordered_query2531
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 37 10 52 153 2 25 3 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3990 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_2165_0709 :
    rowColumnCheck integerGrams directData pair2165 709 = true :=
  row_decoded_column integerGrams directData pair2165 pair0709 709 pair_query0709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair0709 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2165
    pair0709 52 59 11 38 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2165.permutations pair_query0709.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2165 pair0709 2165 709 205 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2165 pair_query0709 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 38 59 145 2 12 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3495 ordered_query2605 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 11 59 92 3 15 4 18
    (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3522 ordered_query0796 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 11 38 52 92 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3964 ordered_query2598
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 38 11 52 145 2 26 3 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3991 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) )) scalar056_06)

theorem coefficient_2165_0874 :
    rowColumnCheck integerGrams directData pair2165 874 = true :=
  row_decoded_column integerGrams directData pair2165 pair0874 874 pair_query0874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair0874 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2165 pair0874 52 59 14 41 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2165.permutations
    pair_query0874.permutations (row_hnum_of_cached_queries integerGrams directData pair2165 pair0874 2165 874 205 3 8 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2165
    pair_query0874 holo_map205 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 41 59 157 3 12 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3498 ordered_query2806 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    41 14 59 80 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3525 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 41 52 80 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3967 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 41 14 52 157 3 16 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3994 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0294 (by decide +kernel) )) scalar056_01)

theorem coefficient_2165_2120 :
    rowColumnCheck integerGrams directData pair2165 2120 = true :=
  row_decoded_column integerGrams directData pair2165 pair2120 2120 pair_query2120.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair2120 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2165
    pair2120 52 59 49 62 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2165.permutations pair_query2120.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2165 pair2120 2165 2120 205 3 8 7 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2165 pair_query2120 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 62 59 204 2 15 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3533 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 49 59 1 1 25 22 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3546 ordered_query3342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 49 62 52 1 1 32 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4002
    ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 49 52 204 2 7 6 28
    1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4015 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0202
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2165_2165 :
    rowColumnCheck integerGrams directData pair2165 2165 = true :=
  row_decoded_column integerGrams directData pair2165 pair2165 2165 pair_query2165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2165 pair2165 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2165
    pair2165 52 59 52 59 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2165.permutations pair_query2165.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2165 pair2165 2165 2165 205 3 8 8 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2165 pair_query2165 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 59 59 0 0 52 59 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 59
    52 59 205 3 15 15 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3543 ordered_query3543 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 52 59 52 205 3 16 16 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4005
    ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 52 52 0 0 59 52 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4012 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4005 (by decide +kernel) )) scalar056_13)

theorem coefficient_2166_0237 :
    rowColumnCheck integerGrams directData pair2166 237 = true :=
  row_decoded_column integerGrams directData pair2166 pair0237 237 pair_query0237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair0237 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2166 pair0237 52 60 3 42 0 0 0 0 0 pair_query2166.permutations pair_query0237.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2166 pair0237 2166 237 197 3 8 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2166 pair_query0237 holo_map197 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3
    42 60 213 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 3 60 16 1 25 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query0261 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 3 42 52 16 1 13 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4023 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 3 52 213 3 16 0 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4062 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_2166_0484 :
    rowColumnCheck integerGrams directData pair2166 484 = true :=
  row_decoded_column integerGrams directData pair2166 pair0484 484 pair_query0484.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair0484 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2166
    pair0484 52 60 7 43 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2166.permutations pair_query0484.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2166 pair0484 2166 484 197 3 8 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2166 pair_query0484 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 43 60 209 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3491 ordered_query2941 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 7 60 20 2 22 4 28 (-1)
    1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3527 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 43 52 20 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4027
    ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 43 7 52 209 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4063 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2166_0540 :
    rowColumnCheck integerGrams directData pair2166 540 = true :=
  row_decoded_column integerGrams directData pair2166 pair0540 540 pair_query0540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair0540 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2166 pair0540 52 60 8 40 0 0 0 0 0 pair_query2166.permutations pair_query0540.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2166 pair0540 2166 540 197 3 8 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2166 pair_query0540 holo_map197 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8
    40 60 17 1 15 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3492 ordered_query2740 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0623 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 40 8 60 212 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3524 ordered_query0596 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 8 40 52 212 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4028 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 40 8 52 17 1 33 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4060 ordered_query0588
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1325 (by decide +kernel) )) scalar065_10)

theorem coefficient_2166_0597 :
    rowColumnCheck integerGrams directData pair2166 597 = true :=
  row_decoded_column integerGrams directData pair2166 pair0597 597 pair_query0597.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair0597 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2166
    pair0597 52 60 9 39 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2166.permutations pair_query0597.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2166 pair0597 2166 597 197 3 8 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2166 pair_query0597 holo_map197
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 39 60 25 2 12 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3493 ordered_query2673 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 9 60 220 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3523 ordered_query0663 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 9 39 52 220 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4029 ordered_query2665
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 39 9 52 25 2 27 3 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4059 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) )) scalar056_06)

theorem coefficient_2166_0653 :
    rowColumnCheck integerGrams directData pair2166 653 = true :=
  row_decoded_column integerGrams directData pair2166 pair0653 653 pair_query0653.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2166 pair0653 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2166 pair0653 52 60 10 38 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2166.permutations
    pair_query0653.permutations (row_hnum_of_cached_queries integerGrams directData pair2166 pair0653 2166 653 197 3 8 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2166
    pair_query0653 holo_map197 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 38 60 153 2 12 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3494 ordered_query2606 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    38 10 60 92 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3522 ordered_query0730 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 10 38 52 92 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4030
    ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 38 10 52 153 2 27 3 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4058 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759
    (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
