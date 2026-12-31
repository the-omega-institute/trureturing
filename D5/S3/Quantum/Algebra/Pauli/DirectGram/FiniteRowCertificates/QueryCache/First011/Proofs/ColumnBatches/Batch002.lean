/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch002.coefficient_0690_0633
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0690_0633 :
    rowColumnCheck integerGrams directData pair0690 633 = true :=
  row_decoded_column integerGrams directData pair0690 pair0633 633 pair_query0633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair0633 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0690 pair0633 11 19 10 18 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0690.permutations
    pair_query0633.permutations (row_hnum_of_cached_queries integerGrams directData pair0690 pair0633 690 633 70 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0690
    pair_query0633 holo_map070 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 18 19 8 1 32 24 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0747 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    18 10 19 78 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0755 ordered_query0689 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 10 18 11 78 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1283
    ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 10 11 8 1 34 22 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1291 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1382
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0690_0690 :
    rowColumnCheck integerGrams directData pair0690 690 = true :=
  row_decoded_column integerGrams directData pair0690 pair0690 690 pair_query0690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair0690 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0690
    pair0690 11 19 11 19 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0690.permutations pair_query0690.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0690 pair0690 690 690 70 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0690 pair_query0690 holo_map070 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 19 19 0 0 11 19 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 11 19 70 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0756 ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 11 19 11 70 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1284 ordered_query1284
    mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 19 11 11 0 0 19 11 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1292 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1284 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0690_0746 :
    rowColumnCheck integerGrams directData pair0690 746 = true :=
  row_decoded_column integerGrams directData pair0690 pair0746 746 pair_query0746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair0746 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0690 pair0746 11 19 12 20 0 0 0 0 0 pair_query0690.permutations pair_query0746.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0690 pair0746 690 746 70 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0690 pair_query0746 holo_map070 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    12 20 19 132 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 20 12 19 194 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0757 ordered_query0823 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 12 20 11 194 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1285 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 12 11 132 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0815 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0690_1300 :
    rowColumnCheck integerGrams directData pair0690 1300 = true :=
  row_decoded_column integerGrams directData pair0690 pair1300 1300 pair_query1300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair1300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0690 pair1300 11 19 23 35 0 0 0 0 0 pair_query0690.permutations pair_query1300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0690 pair1300 690 1300 70 2 4 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0690 pair_query1300 holo_map070 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 23
    35 19 230 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 35 23 19 160 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0772 ordered_query1560 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 23 35 11 160 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1296 ordered_query2356
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 35 23 11 230 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1308 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0690_1467 :
    rowColumnCheck integerGrams directData pair0690 1467 = true :=
  row_decoded_column integerGrams directData pair0690 pair1467 1467 pair_query1467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair1467 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0690
    pair1467 11 19 27 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0690.permutations pair_query1467.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0690 pair1467 690 1467 70 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0690 pair_query1467 holo_map070
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 27 36 19 226 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0764 ordered_query2431 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 36 27 19 164 3 5 15 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0773 ordered_query1828 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 27 36 11 164 3 16 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1300 ordered_query2423
    mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 36 27 11 226 3 14 13 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1309 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0690_1500 :
    rowColumnCheck integerGrams directData pair0690 1500 = true :=
  row_decoded_column integerGrams directData pair0690 pair1500 1500 pair_query1500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair1500 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0690 pair1500 11 19 28 30 0 0 0 0 0 pair_query0690.permutations pair_query1500.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0690 pair1500 690 1500 70 2 4 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0690 pair_query1500 holo_map070 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28
    30 19 162 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0765 ordered_query2029 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 30 28 19 228 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query1895 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 28 30 11 228 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1301 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 30 28 11 162 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1303 ordered_query1887
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0690_1542 :
    rowColumnCheck integerGrams directData pair0690 1542 = true :=
  row_decoded_column integerGrams directData pair0690 pair1542 1542 pair_query1542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair1542 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0690 pair1542 11 19 29 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0690.permutations
    pair_query1542.permutations (row_hnum_of_cached_queries integerGrams directData pair0690 pair1542 690 1542 70 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0690
    pair_query1542 holo_map070 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 29 34 19 166 3 5 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0766 ordered_query2297 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    34 29 19 224 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0771 ordered_query1962 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 29 34 11 224 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1302 ordered_query2289 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    34 29 11 166 3 14 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1307 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0690_1955 :
    rowColumnCheck integerGrams directData pair0690 1955 = true :=
  row_decoded_column integerGrams directData pair0690 pair1955 1955 pair_query1955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair1955 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0690 pair1955 11 19 42 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0690.permutations
    pair_query1955.permutations (row_hnum_of_cached_queries integerGrams directData pair0690 pair1955 690 1955 70 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0690
    pair_query1955 holo_map070 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 42 44 19 129 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0779 ordered_query2967 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    44 42 19 199 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0781 ordered_query2833 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 42 44 11 199 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1315
    ordered_query2959 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 44 42 11 129 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1317 ordered_query2825 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0690_2160 :
    rowColumnCheck integerGrams directData pair0690 2160 = true :=
  row_decoded_column integerGrams directData pair0690 pair2160 2160 pair_query2160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair2160 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0690 pair2160 11 19 52 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0690.permutations
    pair_query2160.permutations (row_hnum_of_cached_queries integerGrams directData pair0690 pair2160 690 2160 70 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0690
    pair_query2160 holo_map070 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 52 54 19 145 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0789 ordered_query3637 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    54 52 19 215 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0791 ordered_query3503 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 52 54 11 215 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1325
    ordered_query3629 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 54 52 11 145 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1327 ordered_query3495 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0690_2265 :
    rowColumnCheck integerGrams directData pair0690 2265 = true :=
  row_decoded_column integerGrams directData pair0690 pair2265 2265 pair_query2265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0690 pair2265 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0690 pair2265 11 19 62 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0690.permutations
    pair_query2265.permutations (row_hnum_of_cached_queries integerGrams directData pair0690 pair2265 690 2265 70 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0690
    pair_query2265 holo_map070 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 64 19 144 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0799 ordered_query4307 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 64 62 19 214 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0801 ordered_query4173 mixed_map214 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 62 64 11 214 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1335 ordered_query4299 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    64 62 11 144 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1337 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0691_0217 :
    rowColumnCheck integerGrams directData pair0691 217 = true :=
  row_decoded_column integerGrams directData pair0691 pair0217 217 pair_query0217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair0217 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0691 pair0217 11 20 3 22 0 0 0 0 0 pair_query0691.permutations pair_query0217.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0691 pair0217 691 217 194 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0691 pair_query0217 holo_map194 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3
    22 20 68 1 13 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 22 3 20 134 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0759 ordered_query0221 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 3 22 11 134 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1343 ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 3 11 68 1 24 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) )) scalar065_10)

theorem coefficient_0691_0462 :
    rowColumnCheck integerGrams directData pair0691 462 = true :=
  row_decoded_column integerGrams directData pair0691 pair0462 462 pair_query0462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair0462 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0691
    pair0462 11 20 7 21 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0691.permutations pair_query0462.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0691 pair0462 691 462 194 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0691 pair_query0462
    holo_map194 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 21 20 64 1 23 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0744 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0944 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    21 7 20 130 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0758 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 21 11 130 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1347
    ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 7 11 64 1 34 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1361 ordered_query0480 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1393
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0691_0691 :
    rowColumnCheck integerGrams directData pair0691 691 = true :=
  row_decoded_column integerGrams directData pair0691 pair0691 691 pair_query0691.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair0691 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0691
    pair0691 11 20 11 20 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0691.permutations pair_query0691.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0691 pair0691 691 691 194 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0691 pair_query0691 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 20 20 0 0 11 20 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0757 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 20
    11 20 194 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0757 ordered_query0757 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 20 11 194 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1351
    ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 11 11 0 0 20 11 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1360 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1351 (by decide +kernel) )) scalar056_13)

theorem coefficient_0691_0745 :
    rowColumnCheck integerGrams directData pair0691 745 = true :=
  row_decoded_column integerGrams directData pair0691 pair0745 745 pair_query0745.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair0745 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0691 pair0745 11 20 12 19 0 0 0 0 0 pair_query0691.permutations pair_query0745.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0691 pair0745 691 745 194 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0691 pair_query0745 holo_map194 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    12 19 20 132 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0749 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 19 12 20 70 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0756 ordered_query0824 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 19 11 70 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 12 11 132 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1359 ordered_query0815 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0691_0798 :
    rowColumnCheck integerGrams directData pair0691 798 = true :=
  row_decoded_column integerGrams directData pair0691 pair0798 798 pair_query0798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair0798 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0691 pair0798 11 20 13 18 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0691.permutations
    pair_query0798.permutations (row_hnum_of_cached_queries integerGrams directData pair0691 pair0798 691 798 194 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0691
    pair_query0798 holo_map194 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 18 20 140 2 23 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0750 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    18 13 20 78 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0755 ordered_query0891 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 13 18 11 78 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1353
    ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 13 11 140 2 11 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1358 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0691_0850 :
    rowColumnCheck integerGrams directData pair0691 850 = true :=
  row_decoded_column integerGrams directData pair0691 pair0850 850 pair_query0850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair0850 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0691
    pair0850 11 20 14 17 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0691.permutations pair_query0850.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0691 pair0850 691 850 194 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0691 pair_query0850
    holo_map194 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 17 20 12 2 23 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0751 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17 14 20 206 3 4 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0754 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 17 11 206 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1354 ordered_query1150
    mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 14 11 12 2 11 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1357 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) )) scalar056_06)

theorem coefficient_0691_0901 :
    rowColumnCheck integerGrams directData pair0691 901 = true :=
  row_decoded_column integerGrams directData pair0691 pair0901 901 pair_query0901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair0901 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0691 pair0901 11 20 15 16 0 0 0 0 0 pair_query0691.permutations pair_query0901.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0691 pair0901 691 901 194 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0691 pair_query0901 holo_map194 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 16 20 4 1 23 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0924 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 16 15 20 198 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query1025 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 16 11 198 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1355 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 15 11 4 1 14 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query1016 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0593 (by decide +kernel) )) scalar065_10)

theorem coefficient_0691_1427 :
    rowColumnCheck integerGrams directData pair0691 1427 = true :=
  row_decoded_column integerGrams directData pair0691 pair1427 1427 pair_query1427.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair1427 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0691 pair1427 11 20 26 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0691.permutations
    pair_query1427.permutations (row_hnum_of_cached_queries integerGrams directData pair0691 pair1427 691 1427 194 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0691
    pair_query1427 holo_map194 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 36 20 102 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0763 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    36 26 20 164 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0773 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26 36 11 164 3 17 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1366
    ordered_query2423 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36 26 11 102 2 22 13 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1376 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0691_1541 :
    rowColumnCheck integerGrams directData pair0691 1541 = true :=
  row_decoded_column integerGrams directData pair0691 pair1541 1541 pair_query1541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0691 pair1541 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0691
    pair1541 11 20 29 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0691.permutations pair_query1541.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0691 pair1541 691 1541 194 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0691 pair_query1541 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 29 33 20 166 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0766 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 29 20 100 2 4 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0770 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 33 11 100 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1369
    ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 33 29 11 166 3 15 13
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1373 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0692_0019 :
    rowColumnCheck integerGrams directData pair0692 19 = true :=
  row_decoded_column integerGrams directData pair0692 pair0019 19 pair_query0019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair0019 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0692 pair0019 11 21 0 19 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0692.permutations
    pair_query0019.permutations (row_hnum_of_cached_queries integerGrams directData pair0692 pair0019 692 19 130 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0692
    pair_query0019 holo_map130 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 0 19 21 196 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0737 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    19 0 21 70 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0756 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 19 11 70 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1407
    ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 0 11 196 2 11 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1426 ordered_query0011 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0692_0084 :
    rowColumnCheck integerGrams directData pair0692 84 = true :=
  row_decoded_column integerGrams directData pair0692 pair0084 84 pair_query0084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair0084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0692 pair0084 11 21 1 18 0 0 0 0 0 pair_query0692.permutations pair_query0084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0692 pair0084 692 84 130 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0692 pair_query0084 holo_map130 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1
    18 21 204 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 18 1 21 78 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0755 ordered_query0088 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 1 18 11 78 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1408 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 1 11 204 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1425 ordered_query0078 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0692_0148 :
    rowColumnCheck integerGrams directData pair0692 148 = true :=
  row_decoded_column integerGrams directData pair0692 pair0148 148 pair_query0148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair0148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0692 pair0148 11 21 2 17 0 0 0 0 0 pair_query0692.permutations pair_query0148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0692 pair0148 692 148 130 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0692 pair_query0148 holo_map130 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    2 17 21 76 2 19 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 17 2 21 206 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0754 ordered_query0155 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 2 17 11 206 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1409 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 2 11 76 2 11 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0145 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0692_0211 :
    rowColumnCheck integerGrams directData pair0692 211 = true :=
  row_decoded_column integerGrams directData pair0692 pair0211 211 pair_query0211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair0211 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0692 pair0211 11 21 3 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0692.permutations
    pair_query0211.permutations (row_hnum_of_cached_queries integerGrams directData pair0692 pair0211 692 211 130 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0692
    pair_query0211 holo_map130 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 16 21 68 1 13 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0740 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    16 3 21 198 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0753 ordered_query0222 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 3 16 11 198 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1410
    ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 3 11 68 1 14 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1423 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0563
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0692_0461 :
    rowColumnCheck integerGrams directData pair0692 461 = true :=
  row_decoded_column integerGrams directData pair0692 pair0461 461 pair_query0461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair0461 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0692 pair0461 11 21 7 20 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0692.permutations
    pair_query0461.permutations (row_hnum_of_cached_queries integerGrams directData pair0692 pair0461 692 461 130 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0692
    pair_query0461 holo_map130 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 20 21 64 1 23 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0744 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0954 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 20 7 21 194 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0757 ordered_query0490 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 7 20 11 194 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1414 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 20 7 11 64 1 24 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1427 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0993 (by decide +kernel) )) scalar063_00)

theorem coefficient_0692_0692 :
    rowColumnCheck integerGrams directData pair0692 692 = true :=
  row_decoded_column integerGrams directData pair0692 pair0692 692 pair_query0692.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair0692 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0692
    pair0692 11 21 11 21 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0692.permutations pair_query0692.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0692 pair0692 692 692 130 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0692 pair_query0692 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 21 21 0 0 11 21 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21
    11 21 130 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0758 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 21 11 130 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1418
    ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 11 11 0 0 21 11 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1428 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1418 (by decide +kernel) )) scalar063_06)

theorem coefficient_0692_0907 :
    rowColumnCheck integerGrams directData pair0692 907 = true :=
  row_decoded_column integerGrams directData pair0692 pair0907 907 pair_query0907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair0907 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0692 pair0907 11 21 15 22 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0692.permutations
    pair_query0907.permutations (row_hnum_of_cached_queries integerGrams directData pair0692 pair0907 692 907 130 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0692
    pair_query0907 holo_map130 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 22 21 4 1 23 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0752 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0954 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    22 15 21 134 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0759 ordered_query1026 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 15 22 11 134 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1422
    ordered_query1485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 15 11 4 1 24 33 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1429 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0993
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0692_1298 :
    rowColumnCheck integerGrams directData pair0692 1298 = true :=
  row_decoded_column integerGrams directData pair0692 pair1298 1298 pair_query1298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair1298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0692 pair1298 11 21 23 33 0 0 0 0 0 pair_query0692.permutations pair_query1298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0692 pair1298 692 1298 130 2 3 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0692 pair_query1298 holo_map130 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    23 33 21 230 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 33 23 21 100 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0770 ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 23 33 11 100 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1430 ordered_query2222
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 33 23 11 230 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1440 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0692_1340 :
    rowColumnCheck integerGrams directData pair0692 1340 = true :=
  row_decoded_column integerGrams directData pair0692 pair1340 1340 pair_query1340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair1340 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0692 pair1340 11 21 24 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0692.permutations
    pair_query1340.permutations (row_hnum_of_cached_queries integerGrams directData pair0692 pair1340 692 1340 130 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0692
    pair_query1340 holo_map130 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24 32 21 238 3 4 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0761 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 32 24 21 108 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0769 ordered_query1629 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 24 32 11 108 3 17 9 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1431 ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 32 24 11 238 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1439 ordered_query1619 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0692_1381 :
    rowColumnCheck integerGrams directData pair0692 1381 = true :=
  row_decoded_column integerGrams directData pair0692 pair1381 1381 pair_query1381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair1381 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0692
    pair1381 11 21 25 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0692.permutations pair_query1381.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0692 pair1381 692 1381 130 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0692 pair_query1381 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 31 21 110 3 4 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0762 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 31 25 21 236 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0768 ordered_query1696 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 25 31 11 236 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1432 ordered_query2088
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 31 25 11 110 3 15 9 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1438 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0692_1421 :
    rowColumnCheck integerGrams directData pair0692 1421 = true :=
  row_decoded_column integerGrams directData pair0692 pair1421 1421 pair_query1421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair1421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0692 pair1421 11 21 26 30 0 0 0 0 0 pair_query0692.permutations pair_query1421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0692 pair1421 692 1421 130 2 3 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0692 pair_query1421 holo_map130 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    26 30 21 102 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0763 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 30 26 21 228 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0767 ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 26 30 11 228 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1433 ordered_query2021 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 30 26 11 102 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query1753
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0692_1904 :
    rowColumnCheck integerGrams directData pair0692 1904 = true :=
  row_decoded_column integerGrams directData pair0692 pair1904 1904 pair_query1904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair1904 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0692 pair1904 11 21 40 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0692.permutations
    pair_query1904.permutations (row_hnum_of_cached_queries integerGrams directData pair0692 pair1904 692 1904 130 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0692
    pair_query1904 holo_map130 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 40 44 21 69 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0777 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    44 40 21 199 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0781 ordered_query2701 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 40 44 11 199 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1447
    ordered_query2959 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 40 11 69 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1451 ordered_query2691 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0692_2129 :
    rowColumnCheck integerGrams directData pair0692 2129 = true :=
  row_decoded_column integerGrams directData pair0692 pair2129 2129 pair_query2129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair2129 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0692 pair2129 11 21 50 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0692.permutations
    pair_query2129.permutations (row_hnum_of_cached_queries integerGrams directData pair0692 pair2129 692 2129 130 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0692
    pair_query2129 holo_map130 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 50 54 21 85 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0787 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    54 50 21 215 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0791 ordered_query3371 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 50 54 11 215 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1457
    ordered_query3629 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 50 11 85 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1461 ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0692_2254 :
    rowColumnCheck integerGrams directData pair0692 2254 = true :=
  row_decoded_column integerGrams directData pair0692 pair2254 2254 pair_query2254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0692 pair2254 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0692 pair2254 11 21 60 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0692.permutations
    pair_query2254.permutations (row_hnum_of_cached_queries integerGrams directData pair0692 pair2254 692 2254 130 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0692
    pair_query2254 holo_map130 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 60 64 21 84 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0797 ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 64 60 21 214 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0801 ordered_query4041 mixed_map214 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 60 64 11 214 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1467 ordered_query4299 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    64 60 11 84 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1471 ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0693_0215 :
    rowColumnCheck integerGrams directData pair0693 215 = true :=
  row_decoded_column integerGrams directData pair0693 pair0215 215 pair_query0215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair0215 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0693 pair0215 11 22 3 20 0 0 0 0 0 pair_query0693.permutations pair_query0215.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0693 pair0215 693 215 134 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0693 pair_query0215 holo_map134 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 20
    22 68 1 13 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 20 3 22 194 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0757 ordered_query0223 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 3 20 11 194 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1477 ordered_query1351 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 3 11 68 1 34 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1363 (by decide +kernel) )) scalar065_10)

theorem coefficient_0693_0277 :
    rowColumnCheck integerGrams directData pair0693 277 = true :=
  row_decoded_column integerGrams directData pair0693 pair0277 277 pair_query0277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair0277 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0693 pair0277 11 22 4 19 0 0 0 0 0 pair_query0693.permutations pair_query0277.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0693 pair0277 693 277 134 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0693 pair_query0277 holo_map134 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 19
    22 192 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 19 4 22 70 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0756 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 4 19 11 70 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 4 11 192 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1493 ordered_query0279
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0693_0338 :
    rowColumnCheck integerGrams directData pair0693 338 = true :=
  row_decoded_column integerGrams directData pair0693 pair0338 338 pair_query0338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair0338 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0693
    pair0338 11 22 5 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0693.permutations pair_query0338.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0693 pair0338 693 338 134 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0693 pair_query0338 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 18 22 200 2 23 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0742 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 5 22 78 3 4 5 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0755 ordered_query0357 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 5 18 11 78 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1479 ordered_query1217
    mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 5 11 200 2 11 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) )) scalar056_06)

theorem coefficient_0693_0398 :
    rowColumnCheck integerGrams directData pair0693 398 = true :=
  row_decoded_column integerGrams directData pair0693 pair0398 398 pair_query0398.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair0398 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0693 pair0398 11 22 6 17 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0693.permutations
    pair_query0398.permutations (row_hnum_of_cached_queries integerGrams directData pair0693 pair0398 693 398 134 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0693
    pair_query0398 holo_map134 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 17 22 72 2 23 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    17 6 22 206 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0754 ordered_query0424 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 17 11 206 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1480 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    17 6 11 72 2 11 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1491 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0334 (by decide +kernel) )) scalar056_02)

theorem coefficient_0693_0457 :
    rowColumnCheck integerGrams directData pair0693 457 = true :=
  row_decoded_column integerGrams directData pair0693 pair0457 457 pair_query0457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair0457 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0693 pair0457 11 22 7 16 0 0 0 0 0 pair_query0693.permutations pair_query0457.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0693 pair0457 693 457 134 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0693 pair_query0457 holo_map134 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 16
    22 64 1 23 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0924 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 16 7 22 198 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0753 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 16 11 198 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1481 ordered_query1083 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 7 11 64 1 14 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0593 (by decide +kernel) )) scalar065_10)

theorem coefficient_0693_0693 :
    rowColumnCheck integerGrams directData pair0693 693 = true :=
  row_decoded_column integerGrams directData pair0693 pair0693 693 pair_query0693.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair0693 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0693
    pair0693 11 22 11 22 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0693.permutations pair_query0693.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0693 pair0693 693 693 134 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0693 pair_query0693 holo_map134 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 22 22 0 0 11 22 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 22 11 22 134 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0759 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 22 11 134 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1485 ordered_query1485
    mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 11 11 0 0 22 11 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1496 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1485 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0693_0906 :
    rowColumnCheck integerGrams directData pair0693 906 = true :=
  row_decoded_column integerGrams directData pair0693 pair0906 906 pair_query0906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair0906 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0693
    pair0906 11 22 15 21 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0693.permutations pair_query0906.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0693 pair0906 693 906 134 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0693 pair_query0906 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 21 22 4 1 23 24 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0752 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0944 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 15 22 130 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0758 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 21 11 130 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1489 ordered_query1418
    mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 15 11 4 1 34 33 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1495 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1393 (by decide +kernel) )) scalar036_01)

theorem coefficient_0693_1425 :
    rowColumnCheck integerGrams directData pair0693 1425 = true :=
  row_decoded_column integerGrams directData pair0693 pair1425 1425 pair_query1425.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair1425 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0693
    pair1425 11 22 26 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0693.permutations pair_query1425.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0693 pair1425 693 1425 134 3 5 7 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0693 pair_query1425 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 34 22 102 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0763 ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 34 26 22 224 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0771 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 26 34 11 224 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1500 ordered_query2289
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 34 26 11 102 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1508 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0693_1464 :
    rowColumnCheck integerGrams directData pair0693 1464 = true :=
  row_decoded_column integerGrams directData pair0693 pair1464 1464 pair_query1464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0693 pair1464 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0693 pair1464 11 22 27 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0693.permutations
    pair_query1464.permutations (row_hnum_of_cached_queries integerGrams directData pair0693 pair1464 693 1464 134 3 5 8 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0693
    pair_query1464 holo_map134 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 27 33 22 226 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0764 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 33 27 22 100 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0770 ordered_query1831
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27 33 11 100 2 27 13 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1501 ordered_query2222 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 33 27 11 226 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query1507 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0694_0223 :
    rowColumnCheck integerGrams directData pair0694 223 = true :=
  row_decoded_column integerGrams directData pair0694 pair0223 223 pair_query0223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair0223 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0694
    pair0223 11 23 3 28 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0694.permutations pair_query0223.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0694 pair0223 694 223 230 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0694 pair_query0223 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 28 23 68 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0740 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 3 23 162 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0765 ordered_query0224 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 3 28 11 162 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1544 ordered_query1887 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 3 11 68 1 5 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0212 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0203 (by decide +kernel) )) scalar036_02)

theorem coefficient_0694_0470 :
    rowColumnCheck integerGrams directData pair0694 470 = true :=
  row_decoded_column integerGrams directData pair0694 pair0470 470 pair_query0470.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair0470 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0694 pair0470 11 23 7 29 0 0 0 0 0 pair_query0694.permutations pair_query0470.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0694 pair0470 694 470 230 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0694 pair_query0470 holo_map230 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7
    29 23 64 1 23 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 29 7 23 166 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0766 ordered_query0492 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 7 29 11 166 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1548 ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 7 11 64 1 5 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )) scalar065_10)

theorem coefficient_0694_0526 :
    rowColumnCheck integerGrams directData pair0694 526 = true :=
  row_decoded_column integerGrams directData pair0694 pair0526 526 pair_query0526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair0526 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0694
    pair0526 11 23 8 26 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0694.permutations pair_query0526.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0694 pair0526 694 526 230 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0694 pair_query0526 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 26 23 128 1 12 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0745 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 8 23 102 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0763 ordered_query0559 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 8 26 11 102 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1549 ordered_query1753 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 8 11 128 1 5 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0547 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0202 (by decide +kernel) )) scalar036_02)

theorem coefficient_0694_0583 :
    rowColumnCheck integerGrams directData pair0694 583 = true :=
  row_decoded_column integerGrams directData pair0694 pair0583 583 pair_query0583.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair0583 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0694 pair0583 11 23 9 25 0 0 0 0 0 pair_query0694.permutations pair_query0583.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0694 pair0583 694 583 230 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0694 pair_query0583 holo_map230 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9
    25 23 136 1 32 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 25 9 23 110 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0762 ordered_query0626 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 9 25 11 110 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1550 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 9 11 136 1 5 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0614 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) )) scalar065_10)

theorem coefficient_0694_0639 :
    rowColumnCheck integerGrams directData pair0694 639 = true :=
  row_decoded_column integerGrams directData pair0694 pair0639 639 pair_query0639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair0639 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0694 pair0639 11 23 10 24 0 0 0 0 0 pair_query0694.permutations pair_query0639.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0694 pair0639 694 639 230 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0694 pair_query0639 holo_map230 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 24 23 8 1 32 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1295 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 24 10 23 238 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0761 ordered_query0693 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 10 24 11 238 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1551 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 10 11 8 1 5 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0681 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0222 (by decide +kernel) )) scalar065_10)

theorem coefficient_0694_0694 :
    rowColumnCheck integerGrams directData pair0694 694 = true :=
  row_decoded_column integerGrams directData pair0694 pair0694 694 pair_query0694.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair0694 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0694 pair0694 11 23 11 23 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0694.permutations
    pair_query0694.permutations (row_hnum_of_cached_queries integerGrams directData pair0694 pair0694 694 694 230 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0694
    pair_query0694 holo_map230 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 23 23 0 0 11 23 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0748 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0760 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 23 11 23 230 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0760 ordered_query0760 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 11 23 11 230 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1552 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    23 11 11 0 0 23 11 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1564 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1552 (by decide +kernel) )) scalar036_03)

theorem coefficient_0694_0912 :
    rowColumnCheck integerGrams directData pair0694 912 = true :=
  row_decoded_column integerGrams directData pair0694 pair0912 912 pair_query0912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair0912 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0694 pair0912 11 23 15 27 0 0 0 0 0 pair_query0694.permutations pair_query0912.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0694 pair0912 694 912 230 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0694 pair_query0912 holo_map230 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    15 27 23 4 1 23 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0752 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 27 15 23 226 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0764 ordered_query1028 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 15 27 11 226 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1556 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 15 11 4 1 5 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1568 ordered_query1016 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )) scalar065_10)

theorem coefficient_0694_1118 :
    rowColumnCheck integerGrams directData pair0694 1118 = true :=
  row_decoded_column integerGrams directData pair0694 pair1118 1118 pair_query1118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair1118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0694 pair1118 11 23 19 35 0 0 0 0 0 pair_query0694.permutations pair_query1118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0694 pair1118 694 1118 230 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0694 pair_query1118 holo_map230 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    19 35 23 70 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0756 ordered_query2368 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 35 19 23 160 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0772 ordered_query1296 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 19 35 11 160 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1560 ordered_query2356
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 35 19 11 70 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1576 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0694_1209 :
    rowColumnCheck integerGrams directData pair0694 1209 = true :=
  row_decoded_column integerGrams directData pair0694 pair1209 1209 pair_query1209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0694 pair1209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0694 pair1209 11 23 21 33 0 0 0 0 0 pair_query0694.permutations pair_query1209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0694 pair1209 694 1209 230 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0694 pair_query1209 holo_map230 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    21 33 23 130 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0758 ordered_query2234 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 33 21 23 100 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0770 ordered_query1430 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 21 33 11 100 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1562 ordered_query2222
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 33 21 11 130 2 20 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1574 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0695_0159 :
    rowColumnCheck integerGrams directData pair0695 159 = true :=
  row_decoded_column integerGrams directData pair0695 pair0159 159 pair_query0159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair0159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0695 pair0159 11 24 2 28 0 0 0 0 0 pair_query0695.permutations pair_query0159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0695 pair0159 695 159 238 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0695 pair_query0159 holo_map238 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 2
    28 24 76 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0739 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 28 2 24 162 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0765 ordered_query0158 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 2 28 11 162 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1610 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 28 2 11 76 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1636 ordered_query0145 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0695_0410 :
    rowColumnCheck integerGrams directData pair0695 410 = true :=
  row_decoded_column integerGrams directData pair0695 pair0410 410 pair_query0410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair0410 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0695 pair0410 11 24 6 29 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0695.permutations
    pair_query0410.permutations (row_hnum_of_cached_queries integerGrams directData pair0695 pair0410 695 410 238 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0695
    pair_query0410 holo_map238 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 29 24 72 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    29 6 24 166 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0766 ordered_query0426 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 6 29 11 166 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1614
    ordered_query1954 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 6 11 72 2 3 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1637 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0695_0525 :
    rowColumnCheck integerGrams directData pair0695 525 = true :=
  row_decoded_column integerGrams directData pair0695 pair0525 525 pair_query0525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair0525 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0695 pair0525 11 24 8 25 0 0 0 0 0 pair_query0695.permutations pair_query0525.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0695 pair0525 695 525 238 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0695 pair_query0525 holo_map238 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8
    25 24 128 1 12 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0505 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 25 8 24 110 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0762 ordered_query0560 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 8 25 11 110 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1616 ordered_query1686 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 8 11 128 1 35 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1402 (by decide +kernel) )) scalar065_10)

theorem coefficient_0695_0584 :
    rowColumnCheck integerGrams directData pair0695 584 = true :=
  row_decoded_column integerGrams directData pair0695 pair0584 584 pair_query0584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair0584 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0695
    pair0584 11 24 9 26 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0695.permutations pair_query0584.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0695 pair0584 695 584 238 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0695 pair_query0584
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 26 24 136 1 32 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0746 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    26 9 24 102 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0763 ordered_query0627 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 9 26 11 102 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1617
    ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 26 9 11 136 1 25 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1634 ordered_query0614 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1022
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0695_0638 :
    rowColumnCheck integerGrams directData pair0695 638 = true :=
  row_decoded_column integerGrams directData pair0695 pair0638 638 pair_query0638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair0638 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0695 pair0638 11 24 10 23 0 0 0 0 0 pair_query0695.permutations pair_query0638.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0695 pair0638 695 638 238 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0695 pair_query0638 holo_map238 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    10 23 24 8 1 32 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0747 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1285 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 23 10 24 230 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query0694 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 10 23 11 230 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1618 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 10 11 8 1 15 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0681 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0622 (by decide +kernel) )) scalar065_10)

theorem coefficient_0695_0695 :
    rowColumnCheck integerGrams directData pair0695 695 = true :=
  row_decoded_column integerGrams directData pair0695 pair0695 695 pair_query0695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair0695 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0695
    pair0695 11 24 11 24 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0695.permutations pair_query0695.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0695 pair0695 695 695 238 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0695 pair_query0695 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 24 24 0 0 11 24 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0748 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 24
    11 24 238 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0761 ordered_query0761 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 11 24 11 238 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1619
    ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 11 11 0 0 24 11 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1632 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1619 (by decide +kernel) )) scalar056_13)

theorem coefficient_0695_0860 :
    rowColumnCheck integerGrams directData pair0695 860 = true :=
  row_decoded_column integerGrams directData pair0695 pair0860 860 pair_query0860.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair0860 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0695
    pair0860 11 24 14 27 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0695.permutations pair_query0860.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0695 pair0860 695 860 238 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0695 pair_query0860
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 14 27 24 12 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0751 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    27 14 24 226 3 5 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0764 ordered_query0962 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 14 27 11 226 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1622
    ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 14 11 12 2 3 26 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1635 ordered_query0949 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0695_1070 :
    rowColumnCheck integerGrams directData pair0695 1070 = true :=
  row_decoded_column integerGrams directData pair0695 pair1070 1070 pair_query1070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair1070 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0695
    pair1070 11 24 18 35 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0695.permutations pair_query1070.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0695 pair1070 695 1070 238 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0695 pair_query1070
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 18 35 24 78 3 4 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0755 ordered_query2369 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    35 18 24 160 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0772 ordered_query1230 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 18 35 11 160 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1626 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 35 18 11 78 3 14 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1643 ordered_query1217 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_05)

theorem coefficient_0695_1208 :
    rowColumnCheck integerGrams directData pair0695 1208 = true :=
  row_decoded_column integerGrams directData pair0695 pair1208 1208 pair_query1208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0695 pair1208 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0695 pair1208 11 24 21 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0695.permutations
    pair_query1208.permutations (row_hnum_of_cached_queries integerGrams directData pair0695 pair1208 695 1208 238 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0695
    pair_query1208 holo_map238 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 32 24 130 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0758 ordered_query2168 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    32 21 24 108 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0769 ordered_query1431 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 21 32 11 108 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1629
    ordered_query2155 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 32 21 11 130 2 23 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1640 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0696_0094 :
    rowColumnCheck integerGrams directData pair0696 94 = true :=
  row_decoded_column integerGrams directData pair0696 pair0094 94 pair_query0094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair0094 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0696 pair0094 11 25 1 28 0 0 0 0 0 pair_query0696.permutations pair_query0094.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0696 pair0094 696 94 110 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0696 pair_query0094 holo_map110 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 1 28
    25 204 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0738 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 28 1 25 162 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0765 ordered_query0092 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 1 28 11 162 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1676 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 1 11 204 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0078 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0696_0349 :
    rowColumnCheck integerGrams directData pair0696 349 = true :=
  row_decoded_column integerGrams directData pair0696 pair0349 349 pair_query0349.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair0349 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0696
    pair0349 11 25 5 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0696.permutations pair_query0349.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0696 pair0349 696 349 110 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0696 pair_query0349 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 29 25 200 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0742 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 29 5 25 166 3 5 4 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0766 ordered_query0360 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 5 29 11 166 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1680 ordered_query1954
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 5 11 200 2 3 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) )) scalar056_06)

theorem coefficient_0696_0524 :
    rowColumnCheck integerGrams directData pair0696 524 = true :=
  row_decoded_column integerGrams directData pair0696 pair0524 524 pair_query0524.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair0524 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0696 pair0524 11 25 8 24 0 0 0 0 0 pair_query0696.permutations pair_query0524.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0696 pair0524 696 524 110 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0696 pair_query0524 holo_map110 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 8 24
    25 128 1 12 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0745 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 24 8 25 238 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0761 ordered_query0561 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 8 24 11 238 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1683 ordered_query1619 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 8 11 128 1 25 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1699 ordered_query0547 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) )) scalar065_10)

theorem coefficient_0696_0581 :
    rowColumnCheck integerGrams directData pair0696 581 = true :=
  row_decoded_column integerGrams directData pair0696 pair0581 581 pair_query0581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair0581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0696 pair0581 11 25 9 23 0 0 0 0 0 pair_query0696.permutations pair_query0581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0696 pair0581 696 581 110 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0696 pair_query0581 holo_map110 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 9 23
    25 136 1 32 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0746 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1285 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 23 9 25 230 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0760 ordered_query0628 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 9 23 11 230 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1684 ordered_query1552 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 9 11 136 1 15 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1698 ordered_query0614
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0622 (by decide +kernel) )) scalar065_10)

theorem coefficient_0696_0641 :
    rowColumnCheck integerGrams directData pair0696 641 = true :=
  row_decoded_column integerGrams directData pair0696 pair0641 641 pair_query0641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair0641 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0696
    pair0641 11 25 10 26 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0696.permutations pair_query0641.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0696 pair0641 696 641 110 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0696 pair_query0641 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 10 26 25 8 1 32 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0747 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 10 25 102 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0763 ordered_query0695 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 10 26 11 102 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1685 ordered_query1753
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 10 11 8 1 25 22 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1701 ordered_query0681 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1022 (by decide +kernel) )) scalar036_01)

theorem coefficient_0696_0696 :
    rowColumnCheck integerGrams directData pair0696 696 = true :=
  row_decoded_column integerGrams directData pair0696 pair0696 696 pair_query0696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair0696 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0696
    pair0696 11 25 11 25 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0696.permutations pair_query0696.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0696 pair0696 696 696 110 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0696 pair_query0696 holo_map110 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 25 25 0 0 11 25 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0762 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 25 11 25 110 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0762 ordered_query0762 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 11 25 11 110 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1686 ordered_query1686
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 11 11 0 0 25 11 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1700 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1686 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0696_0807 :
    rowColumnCheck integerGrams directData pair0696 807 = true :=
  row_decoded_column integerGrams directData pair0696 pair0807 807 pair_query0807.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair0807 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0696 pair0807 11 25 13 27 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0696.permutations
    pair_query0807.permutations (row_hnum_of_cached_queries integerGrams directData pair0696 pair0807 696 807 110 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0696
    pair_query0807 holo_map110 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 13 27 25 140 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0750 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    27 13 25 226 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0764 ordered_query0896 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 13 27 11 226 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1688 ordered_query1820 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    27 13 11 140 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1702 ordered_query0882 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0110 (by decide +kernel) )) scalar056_02)

theorem coefficient_0696_1021 :
    rowColumnCheck integerGrams directData pair0696 1021 = true :=
  row_decoded_column integerGrams directData pair0696 pair1021 1021 pair_query1021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair1021 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0696 pair1021 11 25 17 35 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0696.permutations
    pair_query1021.permutations (row_hnum_of_cached_queries integerGrams directData pair0696 pair1021 696 1021 110 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0696
    pair_query1021 holo_map110 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 17 35 25 206 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0754 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    35 17 25 160 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0772 ordered_query1164 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 17 35 11 160 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1692 ordered_query2356 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 35 17 11 206 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1710 ordered_query1150 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0696_1207 :
    rowColumnCheck integerGrams directData pair0696 1207 = true :=
  row_decoded_column integerGrams directData pair0696 pair1207 1207 pair_query1207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0696 pair1207 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0696
    pair1207 11 25 21 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0696.permutations pair_query1207.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0696 pair1207 696 1207 110 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0696 pair_query1207 holo_map110
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 31 25 130 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0758 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 31 21 25 236 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0768 ordered_query1432 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 21 31 11 236 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1696 ordered_query2088
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 21 11 130 2 22 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1706 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
