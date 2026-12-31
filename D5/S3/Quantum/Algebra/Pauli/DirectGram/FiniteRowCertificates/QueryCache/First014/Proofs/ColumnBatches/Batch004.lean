/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch004.coefficient_0869_0226
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0869_0226 :
    rowColumnCheck integerGrams directData pair0869 226 = true :=
  row_decoded_column integerGrams directData pair0869 pair0226 226 pair_query0226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair0226 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0869 pair0226 14 36 3 31 0 0 0 0 0 pair_query0869.permutations pair_query0226.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0869 pair0226 869 226 168 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0869 pair_query0226 holo_map168 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    3 31 36 72 2 18 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 31 3 36 224 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0969 ordered_query0237 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 3 31 14 224 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2415 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 3 14 72 2 13 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2443 ordered_query0215 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0869_0415 :
    rowColumnCheck integerGrams directData pair0869 415 = true :=
  row_decoded_column integerGrams directData pair0869 pair0415 415 pair_query0415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair0415 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0869 pair0415 14 36 6 34 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0869.permutations
    pair_query0415.permutations (row_hnum_of_cached_queries integerGrams directData pair0869 pair0415 869 415 168 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0869
    pair_query0415 holo_map168 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 34 36 68 1 32 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0944 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1306 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 34 6 36 236 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0972 ordered_query0438 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 6 34 14 236 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2418 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 34 6 14 68 1 36 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2446 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1462 (by decide +kernel) )) scalar063_00)

theorem coefficient_0869_0650 :
    rowColumnCheck integerGrams directData pair0869 650 = true :=
  row_decoded_column integerGrams directData pair0869 pair0650 650 pair_query0650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair0650 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0869 pair0650 14 36 10 35 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0869.permutations
    pair_query0650.permutations (row_hnum_of_cached_queries integerGrams directData pair0869 pair0650 869 650 168 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0869
    pair_query0650 holo_map168 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 35 36 4 1 32 26 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0948 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    35 10 36 172 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0973 ordered_query0706 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 10 35 14 172 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2422
    ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 10 14 4 1 36 22 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2447 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1462
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0869_0869 :
    rowColumnCheck integerGrams directData pair0869 869 = true :=
  row_decoded_column integerGrams directData pair0869 pair0869 869 pair_query0869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair0869 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0869
    pair0869 14 36 14 36 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0869.permutations pair_query0869.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0869 pair0869 869 869 168 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0869 pair_query0869 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 36 36 0 0 14 36 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0974 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36
    14 36 168 2 4 4 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0974 ordered_query0974 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 14 36 14 168 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2426 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 36 14 14 0 0 36 14 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2448 ordered_query0952 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2426 (by decide +kernel) )) scalar063_06)

theorem coefficient_0869_0961 :
    rowColumnCheck integerGrams directData pair0869 961 = true :=
  row_decoded_column integerGrams directData pair0869 pair0961 961 pair_query0961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair0961 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0869 pair0961 14 36 16 25 0 0 0 0 0 pair_query0869.permutations pair_query0961.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0869 pair0961 869 961 168 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0869 pair_query0961 holo_map168 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    16 25 36 202 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0954 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 25 16 36 98 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0963 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 25 14 98 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2428 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 16 14 202 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2437 ordered_query1086 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0869_1012 :
    rowColumnCheck integerGrams directData pair0869 1012 = true :=
  row_decoded_column integerGrams directData pair0869 pair1012 1012 pair_query1012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair1012 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0869
    pair1012 14 36 17 26 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0869.permutations pair_query1012.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0869 pair1012 869 1012 168 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0869 pair_query1012 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 17 26 36 194 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0955 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 26 17 36 106 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0964 ordered_query1175 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 17 26 14 106 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2429 ordered_query1756
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 17 14 194 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2438 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0869_1058 :
    rowColumnCheck integerGrams directData pair0869 1058 = true :=
  row_decoded_column integerGrams directData pair0869 pair1058 1058 pair_query1058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair1058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0869 pair1058 14 36 18 23 0 0 0 0 0 pair_query0869.permutations pair_query1058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0869 pair1058 869 1058 168 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0869 pair_query1058 holo_map168 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    14 18 23 36 66 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0956 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 23 18 36 234 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 23 14 234 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2430 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 18 14 66 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2435 ordered_query1220 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0869_1107 :
    rowColumnCheck integerGrams directData pair0869 1107 = true :=
  row_decoded_column integerGrams directData pair0869 pair1107 1107 pair_query1107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair1107 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0869 pair1107 14 36 19 24 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0869.permutations
    pair_query1107.permutations (row_hnum_of_cached_queries integerGrams directData pair0869 pair1107 869 1107 168 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0869
    pair_query1107 holo_map168 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 24 36 74 3 3 14 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0957 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    24 19 36 226 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0962 ordered_query1309 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 19 24 14 226 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2431 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    24 19 14 74 3 17 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2436 ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0316 (by decide +kernel) )) scalar063_02)

theorem coefficient_0869_1879 :
    rowColumnCheck integerGrams directData pair0869 1879 = true :=
  row_decoded_column integerGrams directData pair0869 pair1879 1879 pair_query1879.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair1879 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0869 pair1879 14 36 39 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0869.permutations
    pair_query1879.permutations (row_hnum_of_cached_queries integerGrams directData pair0869 pair1879 869 1879 168 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0869
    pair_query1879 holo_map168 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 46 36 65 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0977 ordered_query3118 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    46 39 36 233 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0984 ordered_query2649 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 39 46 14 233 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2451
    ordered_query3096 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 46 39 14 65 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2458 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0869_2114 :
    rowColumnCheck integerGrams directData pair0869 2114 = true :=
  row_decoded_column integerGrams directData pair0869 pair2114 2114 pair_query2114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair2114 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0869 pair2114 14 36 49 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0869.permutations
    pair_query2114.permutations (row_hnum_of_cached_queries integerGrams directData pair0869 pair2114 869 2114 168 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0869
    pair_query2114 holo_map168 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 56 36 81 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0987 ordered_query3788 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    56 49 36 249 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0994 ordered_query3319 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 49 56 14 249 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2461
    ordered_query3766 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 56 49 14 81 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2468 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0869_2249 :
    rowColumnCheck integerGrams directData pair0869 2249 = true :=
  row_decoded_column integerGrams directData pair0869 pair2249 2249 pair_query2249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair2249 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0869 pair2249 14 36 59 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0869.permutations
    pair_query2249.permutations (row_hnum_of_cached_queries integerGrams directData pair0869 pair2249 869 2249 168 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0869
    pair_query2249 holo_map168 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 66 36 80 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0997 ordered_query4458 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 66 59 36 248 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1004 ordered_query3989 First066Data.first066_mixed_map248
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 59 66 14 248 4 2 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2471 ordered_query4436 First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 36 66 59 14 80 2 7 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2478 ordered_query3967
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208 (by decide +kernel) )) scalar063_05)

theorem coefficient_0870_0174 :
    rowColumnCheck integerGrams directData pair0870 174 = true :=
  row_decoded_column integerGrams directData pair0870 pair0174 174 pair_query0174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair0174 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0870
    pair0174 14 37 2 43 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0870.permutations pair_query0174.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0870 pair0174 870 174 201 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0870 pair_query0174 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 43 37 64 1 12 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0940 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 2 37 137 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0981 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 2 43 14 137 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2481 ordered_query2895 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 2 14 64 1 7 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0282 (by decide +kernel) )) scalar036_02)

theorem coefficient_0870_0423 :
    rowColumnCheck integerGrams directData pair0870 423 = true :=
  row_decoded_column integerGrams directData pair0870 pair0423 423 pair_query0423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair0423 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0870 pair0423 14 37 6 42 0 0 0 0 0 pair_query0870.permutations pair_query0423.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0870 pair0423 870 423 201 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0870 pair_query0423 holo_map201 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6
    42 37 68 1 32 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1297 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 42 6 37 141 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0980 ordered_query0439 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 6 42 14 141 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2485 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 6 14 68 1 7 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0302 (by decide +kernel) )) scalar065_10)

theorem coefficient_0870_0656 :
    rowColumnCheck integerGrams directData pair0870 656 = true :=
  row_decoded_column integerGrams directData pair0870 pair0656 656 pair_query0656.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair0656 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0870 pair0656 14 37 10 41 0 0 0 0 0 pair_query0870.permutations pair_query0656.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0870 pair0656 870 656 201 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0870 pair_query0656 holo_map201 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    10 41 37 4 1 32 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1297 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 41 10 37 205 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0979 ordered_query0707 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 10 41 14 205 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2489 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 10 14 4 1 7 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0684 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0302 (by decide +kernel) )) scalar065_10)

theorem coefficient_0870_0765 :
    rowColumnCheck integerGrams directData pair0870 765 = true :=
  row_decoded_column integerGrams directData pair0870 pair0765 765 pair_query0765.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair0765 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0870
    pair0765 14 37 12 39 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0870.permutations pair_query0765.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0870 pair0765 870 765 201 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0870 pair_query0765 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 39 37 136 1 13 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0950 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 12 37 65 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0977 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 12 39 14 65 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2491 ordered_query2627 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 12 14 136 1 7 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0283 (by decide +kernel) )) scalar036_02)

theorem coefficient_0870_0820 :
    rowColumnCheck integerGrams directData pair0870 820 = true :=
  row_decoded_column integerGrams directData pair0870 pair0820 820 pair_query0820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair0820 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0870 pair0820 14 37 13 40 0 0 0 0 0 pair_query0870.permutations pair_query0820.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0870 pair0820 870 820 201 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0870 pair_query0820 holo_map201 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    13 40 37 128 1 23 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0937 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 40 13 37 73 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0978 ordered_query0908 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 13 40 14 73 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2492 ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 13 14 128 1 7 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0885
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0870_0870 :
    rowColumnCheck integerGrams directData pair0870 870 = true :=
  row_decoded_column integerGrams directData pair0870 pair0870 870 pair_query0870.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair0870 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0870 pair0870 14 37 14 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0870.permutations
    pair_query0870.permutations (row_hnum_of_cached_queries integerGrams directData pair0870 pair0870 870 870 201 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0870
    pair_query0870 holo_map201 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 37 37 0 0 14 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0952 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0975 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 37 14 37 201 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0975 ordered_query0975 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 14 37 14 201 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2493 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 14 14 0 0 37 14 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2493 (by decide +kernel) )) scalar036_03)

theorem coefficient_0870_0923 :
    rowColumnCheck integerGrams directData pair0870 923 = true :=
  row_decoded_column integerGrams directData pair0870 pair0923 923 pair_query0923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair0923 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0870 pair0923 14 37 15 38 0 0 0 0 0 pair_query0870.permutations pair_query0923.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0870 pair0923 870 923 201 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0870 pair_query0923 holo_map201 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 38 37 8 1 23 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0937 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 38 15 37 193 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0976 ordered_query1042 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 15 38 14 193 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2494 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 15 14 8 1 7 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query1019 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0870_2121 :
    rowColumnCheck integerGrams directData pair0870 2121 = true :=
  row_decoded_column integerGrams directData pair0870 pair2121 2121 pair_query2121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair2121 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0870 pair2121 14 37 49 63 0 0 0 0 0 pair_query0870.permutations pair_query2121.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0870 pair2121 870 2121 201 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0870 pair_query2121 holo_map201 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49
    63 37 81 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0987 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 63 49 37 152 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1001 ordered_query3320 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 49 63 14 152 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2528 ordered_query4235
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 63 49 14 81 2 20 12 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2542 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0870_2179 :
    rowColumnCheck integerGrams directData pair0870 2179 = true :=
  row_decoded_column integerGrams directData pair0870 pair2179 2179 pair_query2179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0870 pair2179 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0870 pair2179 14 37 53 59 0 0 0 0 0 pair_query0870.permutations pair_query2179.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0870 pair2179 870 2179 201 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0870 pair_query2179 holo_map201 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53
    59 37 153 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0991 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 59 53 37 80 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0997 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 53 59 14 80 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2532 ordered_query3967
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 59 53 14 153 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2538 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0871_0238 :
    rowColumnCheck integerGrams directData pair0871 238 = true :=
  row_decoded_column integerGrams directData pair0871 pair0238 238 pair_query0238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair0238 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0871 pair0238 14 38 3 43 0 0 0 0 0 pair_query0871.permutations pair_query0238.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0871 pair0238 871 238 193 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0871 pair_query0238 holo_map193 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3
    43 38 72 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 43 3 38 137 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0981 ordered_query0239 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 3 43 14 137 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2549 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 3 14 72 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0215 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_0871_0483 :
    rowColumnCheck integerGrams directData pair0871 483 = true :=
  row_decoded_column integerGrams directData pair0871 pair0483 483 pair_query0483.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair0483 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0871 pair0483 14 38 7 42 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0871.permutations
    pair_query0483.permutations (row_hnum_of_cached_queries integerGrams directData pair0871 pair0483 871 483 193 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0871
    pair_query0483 holo_map193 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 42 38 76 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0945 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    42 7 38 141 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0980 ordered_query0507 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 7 42 14 141 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2553
    ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 7 14 76 2 5 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2588 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0871_0712 :
    rowColumnCheck integerGrams directData pair0871 712 = true :=
  row_decoded_column integerGrams directData pair0871 pair0712 712 pair_query0712.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair0712 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0871
    pair0712 14 38 11 41 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0871.permutations pair_query0712.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0871 pair0712 871 712 193 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0871 pair_query0712
    holo_map193 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 41 38 12 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0949 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    41 11 38 205 3 6 4 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0979 ordered_query0775 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 11 41 14 205 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2557
    ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 11 14 12 2 5 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0871_0766 :
    rowColumnCheck integerGrams directData pair0871 766 = true :=
  row_decoded_column integerGrams directData pair0871 pair0766 766 pair_query0766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair0766 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0871 pair0766 14 38 12 40 0 0 0 0 0 pair_query0871.permutations pair_query0766.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0871 pair0766 871 766 193 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0871 pair_query0766 holo_map193 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    12 40 38 136 1 13 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0557 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 40 12 38 73 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0978 ordered_query0842 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 12 40 14 73 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2558 ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 12 14 136 1 27 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0818
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1083 (by decide +kernel) )) scalar065_10)

theorem coefficient_0871_0819 :
    rowColumnCheck integerGrams directData pair0871 819 = true :=
  row_decoded_column integerGrams directData pair0871 pair0819 819 pair_query0819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair0819 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0871
    pair0819 14 38 13 39 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0871.permutations pair_query0819.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0871 pair0819 871 819 193 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0871 pair_query0819
    holo_map193 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 39 38 128 1 23 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0951 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0947 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    39 13 38 65 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0977 ordered_query0909 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 13 39 14 65 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2559
    ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 13 14 128 1 37 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2585 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1513
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0871_0871 :
    rowColumnCheck integerGrams directData pair0871 871 = true :=
  row_decoded_column integerGrams directData pair0871 pair0871 871 pair_query0871.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair0871 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0871
    pair0871 14 38 14 38 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0871.permutations pair_query0871.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0871 pair0871 871 871 193 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0871 pair_query0871 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 38 38 0 0 14 38 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0976 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 38
    14 38 193 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0976 ordered_query0976 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 14 38 14 193 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2560
    ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 14 14 0 0 38 14 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2584 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2560 (by decide +kernel) )) scalar056_13)

theorem coefficient_0871_0922 :
    rowColumnCheck integerGrams directData pair0871 922 = true :=
  row_decoded_column integerGrams directData pair0871 pair0922 922 pair_query0922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair0922 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0871 pair0922 14 38 15 37 0 0 0 0 0 pair_query0871.permutations pair_query0922.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0871 pair0922 871 922 193 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0871 pair_query0922 holo_map193 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 37 38 8 1 23 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0927 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 37 15 38 201 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0975 ordered_query1043 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 15 37 14 201 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2561 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 15 14 8 1 17 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2583 ordered_query1019 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0871_2138 :
    rowColumnCheck integerGrams directData pair0871 2138 = true :=
  row_decoded_column integerGrams directData pair0871 pair2138 2138 pair_query2138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair2138 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0871
    pair2138 14 38 50 63 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0871.permutations pair_query2138.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0871 pair2138 871 2138 193 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0871 pair_query2138 holo_map193
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 50 63 38 89 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0988 ordered_query4259 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 63 50 38 152 2 4 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1001 ordered_query3388 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 50 63 14 152 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2596
    ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 63 50 14 89 3 14 10
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2609 ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0871_2180 :
    rowColumnCheck integerGrams directData pair0871 2180 = true :=
  row_decoded_column integerGrams directData pair0871 pair2180 2180 pair_query2180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0871 pair2180 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0871 pair2180 14 38 53 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0871.permutations
    pair_query2180.permutations (row_hnum_of_cached_queries integerGrams directData pair0871 pair2180 871 2180 193 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0871
    pair_query2180 holo_map193 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 60 38 153 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0991 ordered_query4058 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    60 53 38 88 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0998 ordered_query3589 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 53 60 14 88 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2599
    ordered_query4034 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 60 53 14 153 2 22 13 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2606 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0872_0043 :
    rowColumnCheck integerGrams directData pair0872 43 = true :=
  row_decoded_column integerGrams directData pair0872 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair0043 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0872 pair0043 14 39 0 43 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0872.permutations
    pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData pair0872 pair0043 872 43 65 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0872
    pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 43 39 200 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0938 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    43 0 39 137 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0981 ordered_query0039 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 0 43 14 137 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2613
    ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 0 14 200 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2656 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0872_0300 :
    rowColumnCheck integerGrams directData pair0872 300 = true :=
  row_decoded_column integerGrams directData pair0872 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair0300 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0872 pair0300 14 39 4 42 0 0 0 0 0 pair_query0872.permutations pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0872 pair0300 872 300 65 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0872 pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4
    42 39 204 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 42 4 39 141 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0980 ordered_query0307 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 4 42 14 141 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2617 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 4 14 204 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0282 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0872_0541 :
    rowColumnCheck integerGrams directData pair0872 541 = true :=
  row_decoded_column integerGrams directData pair0872 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair0541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0872 pair0541 14 39 8 41 0 0 0 0 0 pair_query0872.permutations pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0872 pair0541 872 541 65 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0872 pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8
    41 39 140 2 25 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 41 8 39 205 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0979 ordered_query0575 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 8 41 14 205 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2621 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 8 14 140 2 5 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0550 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0872_0763 :
    rowColumnCheck integerGrams directData pair0872 763 = true :=
  row_decoded_column integerGrams directData pair0872 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair0763 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0872 pair0763 14 39 12 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0872.permutations
    pair_query0763.permutations (row_hnum_of_cached_queries integerGrams directData pair0872 pair0763 872 763 65 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0872
    pair_query0763 holo_map065 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 37 39 136 1 13 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0950 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    37 12 39 201 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0975 ordered_query0843 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 12 37 14 201 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2625
    ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 12 14 136 1 17 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2650 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0683
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0872_0818 :
    rowColumnCheck integerGrams directData pair0872 818 = true :=
  row_decoded_column integerGrams directData pair0872 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair0818 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0872 pair0818 14 39 13 38 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0872.permutations
    pair_query0818.permutations (row_hnum_of_cached_queries integerGrams directData pair0872 pair0818 872 818 65 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0872
    pair_query0818 holo_map065 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 38 39 128 1 23 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0951 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0957 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 38 13 39 193 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0976 ordered_query0910 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 13 38 14 193 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2626 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 39 38 13 14 128 1 27 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2651 ordered_query0885 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1113 (by decide +kernel) )) scalar063_00)

theorem coefficient_0872_0872 :
    rowColumnCheck integerGrams directData pair0872 872 = true :=
  row_decoded_column integerGrams directData pair0872 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair0872 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0872
    pair0872 14 39 14 39 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0872.permutations pair_query0872.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0872 pair0872 872 872 65 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0872 pair_query0872 holo_map065 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 39 39 0 0 14 39 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0977 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 14 39 65 2 3 3 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0977 ordered_query0977 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 14 39 14 65 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2627 ordered_query2627
    mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 14 14 0 0 39 14 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2652 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2627 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0872_0925 :
    rowColumnCheck integerGrams directData pair0872 925 = true :=
  row_decoded_column integerGrams directData pair0872 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair0925 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0872 pair0925 14 39 15 40 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0872.permutations
    pair_query0925.permutations (row_hnum_of_cached_queries integerGrams directData pair0872 pair0925 872 925 65 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0872
    pair_query0925 holo_map065 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 40 39 8 1 23 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0953 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0957 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    40 15 39 73 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0978 ordered_query1044 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 15 40 14 73 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2628
    ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 15 14 8 1 27 33 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2653 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1113
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0872_1265 :
    rowColumnCheck integerGrams directData pair0872 1265 = true :=
  row_decoded_column integerGrams directData pair0872 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair1265 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0872 pair1265 14 39 22 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0872.permutations
    pair_query1265.permutations (row_hnum_of_cached_queries integerGrams directData pair0872 pair1265 872 1265 65 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0872
    pair_query1265 holo_map065 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 44 39 138 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0960 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    44 22 39 203 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0982 ordered_query1513 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 22 44 14 203 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2635
    ordered_query2962 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 22 14 138 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2657 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0872_1553 :
    rowColumnCheck integerGrams directData pair0872 1553 = true :=
  row_decoded_column integerGrams directData pair0872 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair1553 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0872 pair1553 14 39 29 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0872.permutations
    pair_query1553.permutations (row_hnum_of_cached_queries integerGrams directData pair0872 pair1553 872 1553 65 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0872
    pair_query1553 holo_map065 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 45 39 170 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0967 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    45 29 39 235 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0983 ordered_query1982 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 29 45 14 235 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2642
    ordered_query3029 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 29 14 170 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2658 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0872_1792 :
    rowColumnCheck integerGrams directData pair0872 1792 = true :=
  row_decoded_column integerGrams directData pair0872 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair1792 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0872 pair1792 14 39 36 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0872.permutations
    pair_query1792.permutations (row_hnum_of_cached_queries integerGrams directData pair0872 pair1792 872 1792 65 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0872
    pair_query1792 holo_map065 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 46 39 168 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0974 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 46 36 39 233 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0984 ordered_query2451 mixed_map233 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 36 46 14 233 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2649 ordered_query3096 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    46 36 14 168 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2659 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0872_2084 :
    rowColumnCheck integerGrams directData pair0872 2084 = true :=
  row_decoded_column integerGrams directData pair0872 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair2084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0872 pair2084 14 39 47 63 0 0 0 0 0 pair_query0872.permutations pair_query2084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0872 pair2084 872 2084 65 2 3 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0872 pair_query2084 holo_map065 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 47
    63 39 217 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0985 ordered_query4260 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 63 47 39 152 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1001 ordered_query3188 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 47 63 14 152 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2660 ordered_query4235
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 63 47 14 217 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2676 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0872_2153 :
    rowColumnCheck integerGrams directData pair0872 2153 = true :=
  row_decoded_column integerGrams directData pair0872 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair2153 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0872 pair2153 14 39 51 62 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0872.permutations
    pair_query2153.permutations (row_hnum_of_cached_queries integerGrams directData pair0872 pair2153 872 2153 65 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0872
    pair_query2153 holo_map065 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 51 62 39 221 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0989 ordered_query4193 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 62 51 39 156 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1000 ordered_query3456 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 51 62 14 156 3 16 12 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2664 ordered_query4168 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 39 62 51 14 221 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2675 ordered_query3431 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0872_2167 :
    rowColumnCheck integerGrams directData pair0872 2167 = true :=
  row_decoded_column integerGrams directData pair0872 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair2167 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0872
    pair2167 14 39 52 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0872.permutations pair_query2167.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0872 pair2167 872 2167 65 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0872 pair_query2167 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 61 39 157 3 6 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0990 ordered_query4126 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 61 52 39 220 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0999 ordered_query3523 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 52 61 14 220 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2665 ordered_query4101
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 61 52 14 157 3 14 12 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2674 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0872_2177 :
    rowColumnCheck integerGrams directData pair0872 2177 = true :=
  row_decoded_column integerGrams directData pair0872 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0872 pair2177 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0872 pair2177 14 39 53 57 0 0 0 0 0 pair_query0872.permutations pair_query2177.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0872 pair2177 872 2177 65 2 3 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0872 pair_query2177 holo_map065 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53
    57 39 153 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0991 ordered_query3858 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 57 53 39 216 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0995 ordered_query3590 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 53 57 14 216 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2666 ordered_query3833 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 57 53 14 153 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2670 ordered_query3565
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0873_0109 :
    rowColumnCheck integerGrams directData pair0873 109 = true :=
  row_decoded_column integerGrams directData pair0873 pair0109 109 pair_query0109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair0109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0873 pair0109 14 40 1 43 0 0 0 0 0 pair_query0873.permutations pair_query0109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0873 pair0109 873 109 73 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0873 pair_query0109 holo_map073 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 43
    40 192 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 43 1 40 137 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0981 ordered_query0107 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 1 43 14 137 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2681 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 1 14 192 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0081 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_0873_0362 :
    rowColumnCheck integerGrams directData pair0873 362 = true :=
  row_decoded_column integerGrams directData pair0873 pair0362 362 pair_query0362.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair0362 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0873
    pair0362 14 40 5 42 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0873.permutations pair_query0362.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0873 pair0362 873 362 73 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0873 pair_query0362 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 42 40 196 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0943 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 5 40 141 3 6 3 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0980 ordered_query0375 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 5 42 14 141 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2685 ordered_query2828
    mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 5 14 196 2 5 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163 (by decide +kernel) )) scalar056_06)

theorem coefficient_0873_0599 :
    rowColumnCheck integerGrams directData pair0873 599 = true :=
  row_decoded_column integerGrams directData pair0873 pair0599 599 pair_query0599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair0599 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0873 pair0599 14 40 9 41 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0873.permutations
    pair_query0599.permutations (row_hnum_of_cached_queries integerGrams directData pair0873 pair0599 873 599 73 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0873
    pair_query0599 holo_map073 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 41 40 132 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0947 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    41 9 40 205 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0979 ordered_query0643 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 9 41 14 205 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2689 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    41 9 14 132 2 5 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2721 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0163 (by decide +kernel) )) scalar056_02)

theorem coefficient_0873_0764 :
    rowColumnCheck integerGrams directData pair0873 764 = true :=
  row_decoded_column integerGrams directData pair0873 pair0764 764 pair_query0764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair0764 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0873 pair0764 14 40 12 38 0 0 0 0 0 pair_query0873.permutations pair_query0764.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0873 pair0764 873 764 73 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0873 pair_query0764 holo_map073 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 38
    40 136 1 13 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 38 12 40 193 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0976 ordered_query0844 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 12 38 14 193 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2692 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 12 14 136 1 37 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2718 ordered_query0818
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1483 (by decide +kernel) )) scalar065_10)

theorem coefficient_0873_0817 :
    rowColumnCheck integerGrams directData pair0873 817 = true :=
  row_decoded_column integerGrams directData pair0873 pair0817 817 pair_query0817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair0817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0873 pair0817 14 40 13 37 0 0 0 0 0 pair_query0873.permutations pair_query0817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0873 pair0817 873 817 73 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0873 pair_query0817 holo_map073 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 37
    40 128 1 23 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0927 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 37 13 40 201 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0975 ordered_query0911 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 13 37 14 201 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2693 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 13 14 128 1 17 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2717 ordered_query0885
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0873_0873 :
    rowColumnCheck integerGrams directData pair0873 873 = true :=
  row_decoded_column integerGrams directData pair0873 pair0873 873 pair_query0873.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair0873 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0873
    pair0873 14 40 14 40 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0873.permutations pair_query0873.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0873 pair0873 873 873 73 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0873 pair_query0873 holo_map073 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 40 40 0 0 14 40 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0978 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 40 14 40 73 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0978 ordered_query0978 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 14 40 14 73 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2694 ordered_query2694
    mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 14 14 0 0 40 14 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2720 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2694 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0873_0924 :
    rowColumnCheck integerGrams directData pair0873 924 = true :=
  row_decoded_column integerGrams directData pair0873 pair0924 924 pair_query0924.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair0924 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0873
    pair0924 14 40 15 39 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0873.permutations pair_query0924.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0873 pair0924 873 924 73 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0873 pair_query0924 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 39 40 8 1 23 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0953 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0947 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 15 40 65 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0977 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 15 39 14 65 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2695 ordered_query2627 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 15 14 8 1 37 33 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2719 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1513 (by decide +kernel) )) scalar036_01)

theorem coefficient_0873_2103 :
    rowColumnCheck integerGrams directData pair0873 2103 = true :=
  row_decoded_column integerGrams directData pair0873 pair2103 2103 pair_query2103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair2103 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0873 pair2103 14 40 48 63 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0873.permutations
    pair_query2103.permutations (row_hnum_of_cached_queries integerGrams directData pair0873 pair2103 873 2103 73 3 3 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0873
    pair_query2103 holo_map073 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 48 63 40 209 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0986 ordered_query4261 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 63 48 40 152 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1001 ordered_query3256
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 48 63 14 152 2 27 13 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2728 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 63 48 14 209 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2743 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0873_2178 :
    rowColumnCheck integerGrams directData pair0873 2178 = true :=
  row_decoded_column integerGrams directData pair0873 pair2178 2178 pair_query2178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0873 pair2178 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0873
    pair2178 14 40 53 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0873.permutations pair_query2178.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0873 pair2178 873 2178 73 3 3 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0873 pair_query2178 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 58 40 153 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0991 ordered_query3926 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 58 53 40 208 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0996 ordered_query3591 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 53 58 14 208 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2733 ordered_query3900
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 58 53 14 153 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2738 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0874_0173 :
    rowColumnCheck integerGrams directData pair0874 173 = true :=
  row_decoded_column integerGrams directData pair0874 pair0173 173 pair_query0173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair0173 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0874 pair0173 14 41 2 42 0 0 0 0 0 pair_query0874.permutations pair_query0173.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0874 pair0173 874 173 205 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0874 pair_query0173 holo_map205 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2
    42 41 64 1 12 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 42 2 41 141 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0980 ordered_query0175 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 2 42 14 141 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2749 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 2 14 64 1 37 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query0148 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1482 (by decide +kernel) )) scalar065_10)

theorem coefficient_0874_0424 :
    rowColumnCheck integerGrams directData pair0874 424 = true :=
  row_decoded_column integerGrams directData pair0874 pair0424 424 pair_query0424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair0424 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0874
    pair0424 14 41 6 43 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0874.permutations pair_query0424.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0874 pair0424 874 424 205 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0874 pair_query0424
    holo_map205 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 43 41 68 1 32 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0944 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    43 6 41 137 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0981 ordered_query0443 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 6 43 14 137 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2753
    ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 6 14 68 1 27 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2790 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1102
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0874_0539 :
    rowColumnCheck integerGrams directData pair0874 539 = true :=
  row_decoded_column integerGrams directData pair0874 pair0539 539 pair_query0539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair0539 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0874 pair0539 14 41 8 39 0 0 0 0 0 pair_query0874.permutations pair_query0539.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0874 pair0539 874 539 205 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0874 pair_query0539 holo_map205 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8
    39 41 140 2 25 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 39 8 41 65 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0977 ordered_query0577 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 8 39 14 65 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2755 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 8 14 140 2 14 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0550 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0874_0598 :
    rowColumnCheck integerGrams directData pair0874 598 = true :=
  row_decoded_column integerGrams directData pair0874 pair0598 598 pair_query0598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair0598 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0874 pair0598 14 41 9 40 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0874.permutations
    pair_query0598.permutations (row_hnum_of_cached_queries integerGrams directData pair0874 pair0598 874 598 205 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0874
    pair_query0598 holo_map205 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 40 41 132 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0947 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    40 9 41 73 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0978 ordered_query0644 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 9 40 14 73 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2756
    ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 9 14 132 2 14 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2787 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0874_0652 :
    rowColumnCheck integerGrams directData pair0874 652 = true :=
  row_decoded_column integerGrams directData pair0874 pair0652 652 pair_query0652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair0652 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0874 pair0652 14 41 10 37 0 0 0 0 0 pair_query0874.permutations pair_query0652.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0874 pair0652 874 652 205 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0874 pair_query0652 holo_map205 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    10 37 41 4 1 32 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 37 10 41 201 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0975 ordered_query0711 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 10 37 14 201 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2757 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 10 14 4 1 17 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query0684 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_0874_0709 :
    rowColumnCheck integerGrams directData pair0874 709 = true :=
  row_decoded_column integerGrams directData pair0874 pair0709 709 pair_query0709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair0709 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0874
    pair0709 14 41 11 38 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0874.permutations pair_query0709.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0874 pair0709 874 709 205 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0874 pair_query0709
    holo_map205 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 38 41 12 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0949 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 38 11 41 193 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0976 ordered_query0778 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 11 38 14 193 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2758 ordered_query2560
    mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 11 14 12 2 14 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) )) scalar056_06)

theorem coefficient_0874_0874 :
    rowColumnCheck integerGrams directData pair0874 874 = true :=
  row_decoded_column integerGrams directData pair0874 pair0874 874 pair_query0874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair0874 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0874
    pair0874 14 41 14 41 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0874.permutations pair_query0874.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0874 pair0874 874 874 205 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0874 pair_query0874 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 41 41 0 0 14 41 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0979 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 41
    14 41 205 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0979 ordered_query0979 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 14 41 14 205 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2761
    ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 14 14 0 0 41 14 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2788 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2761 (by decide +kernel) )) scalar056_13)

theorem coefficient_0874_2120 :
    rowColumnCheck integerGrams directData pair0874 2120 = true :=
  row_decoded_column integerGrams directData pair0874 pair2120 2120 pair_query2120.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair2120 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0874
    pair2120 14 41 49 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0874.permutations pair_query2120.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0874 pair2120 874 2120 205 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0874 pair_query2120 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 62 41 81 2 3 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0987 ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 62 49 41 156 3 6 14 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1000 ordered_query3324 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 49 62 14 156 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2796 ordered_query4168
    mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 62 49 14 81 2 23 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2809 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) )) scalar056_06)

theorem coefficient_0874_2165 :
    rowColumnCheck integerGrams directData pair0874 2165 = true :=
  row_decoded_column integerGrams directData pair0874 pair2165 2165 pair_query2165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0874 pair2165 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0874 pair2165 14 41 52 59 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0874.permutations
    pair_query2165.permutations (row_hnum_of_cached_queries integerGrams directData pair0874 pair2165 874 2165 205 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0874
    pair_query2165 holo_map205 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 59 41 157 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0990 ordered_query3994 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    59 52 41 80 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0997 ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 52 59 14 80 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2799 ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 59 52 14 157 3 15 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2806 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0875_0172 :
    rowColumnCheck integerGrams directData pair0875 172 = true :=
  row_decoded_column integerGrams directData pair0875 pair0172 172 pair_query0172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair0172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0875 pair0172 14 42 2 41 0 0 0 0 0 pair_query0875.permutations pair_query0172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0875 pair0172 875 172 141 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0875 pair_query0172 holo_map141 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 41
    42 64 1 12 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 41 2 42 205 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0979 ordered_query0176 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 2 41 14 205 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2816 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 2 14 64 1 27 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2855 ordered_query0148 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1082 (by decide +kernel) )) scalar065_10)

theorem coefficient_0875_0297 :
    rowColumnCheck integerGrams directData pair0875 297 = true :=
  row_decoded_column integerGrams directData pair0875 pair0297 297 pair_query0297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair0297 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0875 pair0297 14 42 4 39 0 0 0 0 0 pair_query0875.permutations pair_query0297.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0875 pair0297 875 297 141 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0875 pair_query0297 holo_map141 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 39
    42 204 2 25 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 39 4 42 65 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0977 ordered_query0310 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 4 39 14 65 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2818 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 4 14 204 2 14 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0282
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0875_0360 :
    rowColumnCheck integerGrams directData pair0875 360 = true :=
  row_decoded_column integerGrams directData pair0875 pair0360 360 pair_query0360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair0360 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0875
    pair0360 14 42 5 40 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0875.permutations pair_query0360.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0875 pair0360 875 360 141 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0875 pair_query0360 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 40 42 196 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0943 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 40 5 42 73 3 3 6 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0978 ordered_query0377 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 5 40 14 73 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2819 ordered_query2694
    mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 5 14 196 2 14 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) )) scalar056_06)

theorem coefficient_0875_0418 :
    rowColumnCheck integerGrams directData pair0875 418 = true :=
  row_decoded_column integerGrams directData pair0875 pair0418 418 pair_query0418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair0418 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0875 pair0418 14 42 6 37 0 0 0 0 0 pair_query0875.permutations pair_query0418.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0875 pair0418 875 418 141 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0875 pair_query0418 holo_map141 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 37
    42 68 1 32 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1287 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 37 6 42 201 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0975 ordered_query0444 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 6 37 14 201 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2820 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 6 14 68 1 17 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2851 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0702 (by decide +kernel) )) scalar065_10)

theorem coefficient_0875_0479 :
    rowColumnCheck integerGrams directData pair0875 479 = true :=
  row_decoded_column integerGrams directData pair0875 pair0479 479 pair_query0479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair0479 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0875 pair0479 14 42 7 38 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0875.permutations
    pair_query0479.permutations (row_hnum_of_cached_queries integerGrams directData pair0875 pair0479 875 479 141 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0875
    pair_query0479 holo_map141 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 38 42 76 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0945 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    38 7 42 193 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0976 ordered_query0511 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 7 38 14 193 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2821 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    38 7 14 76 2 14 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2852 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0415 (by decide +kernel) )) scalar056_02)

theorem coefficient_0875_0658 :
    rowColumnCheck integerGrams directData pair0875 658 = true :=
  row_decoded_column integerGrams directData pair0875 pair0658 658 pair_query0658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair0658 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0875
    pair0658 14 42 10 43 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0875.permutations pair_query0658.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0875 pair0658 875 658 141 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0875 pair_query0658 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 43 42 4 1 32 37 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0948 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 10 42 137 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0981 ordered_query0712 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 10 43 14 137 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2824 ordered_query2895
    mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 10 14 4 1 27 22 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2857 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1102 (by decide +kernel) )) scalar036_01)

theorem coefficient_0875_0875 :
    rowColumnCheck integerGrams directData pair0875 875 = true :=
  row_decoded_column integerGrams directData pair0875 pair0875 875 pair_query0875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0875 pair0875 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0875
    pair0875 14 42 14 42 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0875.permutations pair_query0875.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0875 pair0875 875 875 141 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0875 pair_query0875 holo_map141 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 42 42 0 0 14 42 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0980 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 14 42 141 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0980 ordered_query0980 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 14 42 14 141 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2828 ordered_query2828
    mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 14 14 0 0 42 14 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2856 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2828 (by decide +kernel) ))
    scalar056_13)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
