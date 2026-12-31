/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch005.coefficient_0411_0651
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0411_0651 :
    rowColumnCheck integerGrams directData pair0411 651 = true :=
  row_decoded_column integerGrams directData pair0411 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0651 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0411 pair0651 6 30 10 36 0 0 0 0 0 pair_query0411.permutations pair_query0651.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0411 pair0651 411 651 172 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0651 holo_map172 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 36
    30 64 1 32 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 36 10 30 236 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0438 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10 36 6 236 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2020 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 10 6 64 1 6 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0411_0868 :
    rowColumnCheck integerGrams directData pair0411 868 = true :=
  row_decoded_column integerGrams directData pair0411 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0868 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0411 pair0868 6 30 14 35 0 0 0 0 0 pair_query0411.permutations pair_query0868.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0411 pair0868 411 868 172 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0868 holo_map172 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 35
    30 68 1 22 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 35 14 30 232 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0437 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14 35 6 232 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 14 6 68 1 6 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) )) scalar065_10)

theorem coefficient_0411_1062 :
    rowColumnCheck integerGrams directData pair0411 1062 = true :=
  row_decoded_column integerGrams directData pair0411 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair1062 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0411 pair1062 6 30 18 27 0 0 0 0 0 pair_query0411.permutations pair_query1062.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0411 pair1062 411 1062 172 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0411 pair_query1062 holo_map172 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    18 27 30 6 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0420 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 27 18 30 170 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0429 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 27 6 170 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 18 6 6 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query1212 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0411_1155 :
    rowColumnCheck integerGrams directData pair0411 1155 = true :=
  row_decoded_column integerGrams directData pair0411 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair1155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0411 pair1155 6 30 20 25 0 0 0 0 0 pair_query0411.permutations pair_query1155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0411 pair1155 411 1155 172 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0411 pair_query1155 holo_map172 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    20 25 30 138 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0422 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 25 20 30 38 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0427 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20 25 6 38 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 25 20 6 138 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2035 ordered_query1346 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0412_0229 :
    rowColumnCheck integerGrams directData pair0412 229 = true :=
  row_decoded_column integerGrams directData pair0412 pair0229 229 pair_query0229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0412 pair0229 6 31 3 34 0 0 0 0 0 pair_query0412.permutations pair_query0229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0412 pair0229 412 229 164 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0229 holo_map164 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    34 31 12 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 34 3 31 168 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0436 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 34 6 168 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query2284
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 3 6 12 2 4 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2111 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0412_0291 :
    rowColumnCheck integerGrams directData pair0412 291 = true :=
  row_decoded_column integerGrams directData pair0412 pair0291 291 pair_query0291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0291 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0412 pair0291 6 31 4 33 0 0 0 0 0 pair_query0412.permutations pair_query0291.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0412 pair0291 412 291 164 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0291 holo_map164 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4
    33 31 136 1 11 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0476 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 33 4 31 44 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0435 ordered_query0299 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 4 33 6 44 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2081 ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 4 6 136 1 26 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2110 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1041 (by decide +kernel) )) scalar065_10)

theorem coefficient_0412_0352 :
    rowColumnCheck integerGrams directData pair0412 352 = true :=
  row_decoded_column integerGrams directData pair0412 pair0352 352 pair_query0352.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0352 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0412
    pair0352 6 31 5 32 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0412.permutations pair_query0352.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0412 pair0352 412 352 164 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0352
    holo_map164 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 32 31 128 1 21 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0407 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0866 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    32 5 31 36 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0434 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 32 6 36 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2082 ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 32 5 6 128 1 36 31 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2109 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1471 (by decide +kernel) )) scalar036_01)

theorem coefficient_0412_0412 :
    rowColumnCheck integerGrams directData pair0412 412 = true :=
  row_decoded_column integerGrams directData pair0412 pair0412 412 pair_query0412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0412 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0412
    pair0412 6 31 6 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0412.permutations pair_query0412.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0412 pair0412 412 412 164 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0412 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 31 31 0 0 6 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 31 6
    31 164 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0433 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 31 6 164 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2083
    ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 6 6 0 0 31 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2083 (by decide +kernel) )) scalar056_13)

theorem coefficient_0412_0471 :
    rowColumnCheck integerGrams directData pair0412 471 = true :=
  row_decoded_column integerGrams directData pair0412 pair0471 471 pair_query0471.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0471 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0412 pair0471 6 31 7 30 0 0 0 0 0 pair_query0412.permutations pair_query0471.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0412 pair0471 412 471 164 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0471 holo_map164 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    30 31 8 1 21 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0846 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 30 7 31 172 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0432 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0040
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 30 6 172 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2084 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 7 6 8 1 16 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0671 (by decide +kernel) )) scalar065_10)

theorem coefficient_0412_0707 :
    rowColumnCheck integerGrams directData pair0412 707 = true :=
  row_decoded_column integerGrams directData pair0412 pair0707 707 pair_query0707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0707 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0412 pair0707 6 31 11 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0412.permutations
    pair_query0707.permutations (row_hnum_of_cached_queries integerGrams directData pair0412 pair0707 412 707 164 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0412
    pair_query0707 holo_map164 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 36 31 72 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    36 11 31 236 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0438 ordered_query0768 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 11 36 6 236 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2088 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    36 11 6 72 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2113 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) )) scalar056_02)

theorem coefficient_0412_0920 :
    rowColumnCheck integerGrams directData pair0412 920 = true :=
  row_decoded_column integerGrams directData pair0412 pair0920 920 pair_query0920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0920 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0412
    pair0920 6 31 15 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0412.permutations pair_query0920.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0412 pair0920 412 920 164 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0920 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 35 31 76 2 22 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0417 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 35 15 31 232 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0437 ordered_query1036 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 15 35 6 232 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2092 ordered_query2351
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 15 6 76 2 4 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2112 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) )) scalar056_06)

theorem coefficient_0412_1110 :
    rowColumnCheck integerGrams directData pair0412 1110 = true :=
  row_decoded_column integerGrams directData pair0412 pair1110 1110 pair_query1110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair1110 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0412
    pair1110 6 31 19 27 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0412.permutations pair_query1110.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0412 pair1110 412 1110 164 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0412 pair_query1110
    holo_map164 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 19 27 31 14 3 3 15 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0421 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    27 19 31 170 2 2 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0429 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 27 6 170 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2096
    ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 19 6 14 3 16 10 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2104 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0412_1156 :
    rowColumnCheck integerGrams directData pair0412 1156 = true :=
  row_decoded_column integerGrams directData pair0412 pair1156 1156 pair_query1156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair1156 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0412 pair1156 6 31 20 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0412.permutations
    pair_query1156.permutations (row_hnum_of_cached_queries integerGrams directData pair0412 pair1156 412 1156 164 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0412
    pair_query1156 holo_map164 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 26 31 138 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0422 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    26 20 31 46 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0428 ordered_query1371 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 20 26 6 46 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2097
    ordered_query1748 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 20 6 138 2 26 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2103 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0413_0034 :
    rowColumnCheck integerGrams directData pair0413 34 = true :=
  row_decoded_column integerGrams directData pair0413 pair0034 34 pair_query0034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0034 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0413 pair0034 6 32 0 34 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0413.permutations
    pair_query0034.permutations (row_hnum_of_cached_queries integerGrams directData pair0413 pair0034 413 34 36 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0413
    pair_query0034 holo_map036 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 34 32 140 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    34 0 32 168 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0436 ordered_query0032 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 34 6 168 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2144 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 34 0 6 140 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2178 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) )) scalar063_04)

theorem coefficient_0413_0288 :
    rowColumnCheck integerGrams directData pair0413 288 = true :=
  row_decoded_column integerGrams directData pair0413 pair0288 288 pair_query0288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0288 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0413 pair0288 6 32 4 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0413.permutations
    pair_query0288.permutations (row_hnum_of_cached_queries integerGrams directData pair0413 pair0288 413 288 36 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0413
    pair_query0288 holo_map036 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 30 32 136 1 11 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0406 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    30 4 32 172 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0432 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 30 6 172 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2148
    ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 4 6 136 1 16 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2174 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0641
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0413_0351 :
    rowColumnCheck integerGrams directData pair0413 351 = true :=
  row_decoded_column integerGrams directData pair0413 pair0351 351 pair_query0351.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0351 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0413 pair0351 6 32 5 31 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0413.permutations
    pair_query0351.permutations (row_hnum_of_cached_queries integerGrams directData pair0413 pair0351 413 351 36 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0413
    pair_query0351 holo_map036 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 31 32 128 1 21 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0407 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0876 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 31 5 32 164 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0433 ordered_query0367 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 31 6 164 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2149 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 31 5 6 128 1 26 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2175 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1071 (by decide +kernel) )) scalar063_00)

theorem coefficient_0413_0413 :
    rowColumnCheck integerGrams directData pair0413 413 = true :=
  row_decoded_column integerGrams directData pair0413 pair0413 413 pair_query0413.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0413 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0413
    pair0413 6 32 6 32 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0413.permutations pair_query0413.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0413 pair0413 413 413 36 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0413 holo_map036 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 32 32 0 0 6 32 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 6 32 36 2 3 3 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0434 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 32 6 36 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2150
    ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 6 6 0 0 32 6 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2176 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2150 (by decide +kernel) )) scalar063_06)

theorem coefficient_0413_0474 :
    rowColumnCheck integerGrams directData pair0413 474 = true :=
  row_decoded_column integerGrams directData pair0413 pair0474 474 pair_query0474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0474 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0413 pair0474 6 32 7 33 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0413.permutations
    pair_query0474.permutations (row_hnum_of_cached_queries integerGrams directData pair0413 pair0474 413 474 36 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0413
    pair_query0474 holo_map036 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 33 32 8 1 21 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0409 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0876 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    33 7 32 44 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0435 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 33 6 44 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2151
    ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 7 6 8 1 26 31 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2177 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1071
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0413_0536 :
    rowColumnCheck integerGrams directData pair0413 536 = true :=
  row_decoded_column integerGrams directData pair0413 pair0536 536 pair_query0536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0536 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0413 pair0536 6 32 8 36 0 0 0 0 0 pair_query0413.permutations pair_query0536.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0413 pair0536 413 536 36 2 3 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0536 holo_map036 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 36
    32 200 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 36 8 32 236 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0438 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 8 36 6 236 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2152 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 8 6 200 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2180 ordered_query0542 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0413_0761 :
    rowColumnCheck integerGrams directData pair0413 761 = true :=
  row_decoded_column integerGrams directData pair0413 pair0761 761 pair_query0761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0413 pair0761 6 32 12 35 0 0 0 0 0 pair_query0413.permutations pair_query0761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0413 pair0761 413 761 36 2 3 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0761 holo_map036 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12 35
    32 204 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 35 12 32 232 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0437 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 35 6 232 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2156 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 12 6 204 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2179 ordered_query0810 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0413_0963 :
    rowColumnCheck integerGrams directData pair0413 963 = true :=
  row_decoded_column integerGrams directData pair0413 pair0963 963 pair_query0963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0413 pair0963 6 32 16 27 0 0 0 0 0 pair_query0413.permutations pair_query0963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0413 pair0963 413 963 36 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0963 holo_map036 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    16 27 32 142 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0418 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 27 16 32 170 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0429 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 27 6 170 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2160 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 16 6 142 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2171 ordered_query1078 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0413_1153 :
    rowColumnCheck integerGrams directData pair0413 1153 = true :=
  row_decoded_column integerGrams directData pair0413 pair1153 1153 pair_query1153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair1153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0413 pair1153 6 32 20 23 0 0 0 0 0 pair_query0413.permutations pair_query1153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0413 pair1153 413 1153 36 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0413 pair_query1153 holo_map036 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    20 23 32 138 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0422 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 23 20 32 174 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0425 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 23 6 174 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2164 ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 20 6 138 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2167 ordered_query1346 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0413_1205 :
    rowColumnCheck integerGrams directData pair0413 1205 = true :=
  row_decoded_column integerGrams directData pair0413 pair1205 1205 pair_query1205.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair1205 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0413 pair1205 6 32 21 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0413.permutations
    pair_query1205.permutations (row_hnum_of_cached_queries integerGrams directData pair0413 pair1205 413 1205 36 2 3 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0413
    pair_query1205 holo_map036 holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 21 29 32 202 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0423 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    29 21 32 238 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0431 ordered_query1439 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 29 6 238 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2165 ordered_query1949 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    29 21 6 202 3 16 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2173 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0300 (by decide +kernel) )) scalar063_02)

theorem coefficient_0413_1249 :
    rowColumnCheck integerGrams directData pair0413 1249 = true :=
  row_decoded_column integerGrams directData pair0413 pair1249 1249 pair_query1249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair1249 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0413
    pair1249 6 32 22 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0413.permutations pair_query1249.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0413 pair1249 413 1249 36 2 3 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0413 pair_query1249 holo_map036
    holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 22 28 32 206 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0424 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 28 22 32 234 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0430 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 28 6 234 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2166 ordered_query1882
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 28 22 6 206 3 16 13 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2172 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0413_1932 :
    rowColumnCheck integerGrams directData pair0413 1932 = true :=
  row_decoded_column integerGrams directData pair0413 pair1932 1932 pair_query1932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair1932 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0413 pair1932 6 32 41 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0413.permutations
    pair_query1932.permutations (row_hnum_of_cached_queries integerGrams directData pair0413 pair1932 413 1932 36 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0413
    pair_query1932 holo_map036 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 46 32 137 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0443 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    46 41 32 173 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0448 ordered_query2779 mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 41 46 6 173 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2185
    ordered_query3088 mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 46 41 6 137 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2190 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0413_2147 :
    rowColumnCheck integerGrams directData pair0413 2147 = true :=
  row_decoded_column integerGrams directData pair0413 pair2147 2147 pair_query2147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair2147 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0413 pair2147 6 32 51 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0413.permutations
    pair_query2147.permutations (row_hnum_of_cached_queries integerGrams directData pair0413 pair2147 413 2147 36 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0413
    pair_query2147 holo_map036 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 56 32 153 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0453 ordered_query3784 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    56 51 32 189 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0458 ordered_query3449 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 51 56 6 189 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2195
    ordered_query3758 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 56 51 6 153 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2200 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0413_2262 :
    rowColumnCheck integerGrams directData pair0413 2262 = true :=
  row_decoded_column integerGrams directData pair0413 pair2262 2262 pair_query2262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair2262 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0413 pair2262 6 32 61 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0413.permutations
    pair_query2262.permutations (row_hnum_of_cached_queries integerGrams directData pair0413 pair2262 413 2262 36 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0413
    pair_query2262 holo_map036 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 66 32 152 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0463 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 66 61 32 188 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0468 ordered_query4119 First066Data.first066_mixed_map188
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 61 66 6 188 4 1 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2205 ordered_query4428 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 66 61 6 152 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2210 ordered_query4093
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0414_0100 :
    rowColumnCheck integerGrams directData pair0414 100 = true :=
  row_decoded_column integerGrams directData pair0414 pair0100 100 pair_query0100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0414 pair0100 6 33 1 34 0 0 0 0 0 pair_query0414.permutations pair_query0100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0414 pair0100 414 100 44 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0100 holo_map044 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 34
    33 132 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 34 1 33 168 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0436 ordered_query0100 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 1 34 6 168 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2212 ordered_query2284
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 1 6 132 2 4 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2245 ordered_query0073 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0414_0289 :
    rowColumnCheck integerGrams directData pair0414 289 = true :=
  row_decoded_column integerGrams directData pair0414 pair0289 289 pair_query0289.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0289 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0414 pair0289 6 33 4 31 0 0 0 0 0 pair_query0414.permutations pair_query0289.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0414 pair0289 414 289 44 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0289 holo_map044 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 31
    33 136 1 11 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0466 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 31 4 33 164 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0433 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 4 31 6 164 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2215 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 4 6 136 1 36 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2242 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0414_0350 :
    rowColumnCheck integerGrams directData pair0414 350 = true :=
  row_decoded_column integerGrams directData pair0414 pair0350 350 pair_query0350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0350 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0414 pair0350 6 33 5 30 0 0 0 0 0 pair_query0414.permutations pair_query0350.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0414 pair0350 414 350 44 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0350 holo_map044 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 30
    33 128 1 21 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0846 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 30 5 33 172 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0432 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 30 6 172 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2216 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 5 6 128 1 16 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2241 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0671 (by decide +kernel) )) scalar065_10)

theorem coefficient_0414_0414 :
    rowColumnCheck integerGrams directData pair0414 414 = true :=
  row_decoded_column integerGrams directData pair0414 pair0414 414 pair_query0414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0414 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0414
    pair0414 6 33 6 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0414.permutations pair_query0414.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0414 pair0414 414 414 44 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0414 holo_map044 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 33 33 0 0 6 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 33 6 33 44 3 3 3 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0435 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 33 6 44 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2217 ordered_query2217 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 6 6 0 0 33 6 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2217 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0414_0473 :
    rowColumnCheck integerGrams directData pair0414 473 = true :=
  row_decoded_column integerGrams directData pair0414 pair0473 473 pair_query0473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0473 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0414
    pair0473 6 33 7 32 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0414.permutations pair_query0473.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0414 pair0473 414 473 44 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0473 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 32 33 8 1 21 26 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0409 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0866 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 7 33 36 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0434 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 32 6 36 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2218
    ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 7 6 8 1 36 31 40 1
    1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2243 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1471
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0414_0594 :
    rowColumnCheck integerGrams directData pair0414 594 = true :=
  row_decoded_column integerGrams directData pair0414 pair0594 594 pair_query0594.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0594 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0414
    pair0594 6 33 9 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0414.permutations pair_query0594.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0414 pair0594 414 594 44 3 3 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0594 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 36 33 192 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0411 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 36 9 33 236 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0438 ordered_query0636 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 9 36 6 236 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2220 ordered_query2418
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 9 6 192 2 4 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2247 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) )) scalar056_06)

theorem coefficient_0414_0815 :
    rowColumnCheck integerGrams directData pair0414 815 = true :=
  row_decoded_column integerGrams directData pair0414 pair0815 815 pair_query0815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0815 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0414 pair0815 6 33 13 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0414.permutations
    pair_query0815.permutations (row_hnum_of_cached_queries integerGrams directData pair0414 pair0815 414 815 44 3 3 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0414
    pair_query0815 holo_map044 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 35 33 196 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    35 13 33 232 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0437 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 35 6 232 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2224 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    35 13 6 196 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2246 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0139 (by decide +kernel) )) scalar056_02)

theorem coefficient_0414_1013 :
    rowColumnCheck integerGrams directData pair0414 1013 = true :=
  row_decoded_column integerGrams directData pair0414 pair1013 1013 pair_query1013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair1013 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0414 pair1013 6 33 17 27 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0414.permutations
    pair_query1013.permutations (row_hnum_of_cached_queries integerGrams directData pair0414 pair1013 414 1013 44 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0414
    pair_query1013 holo_map044 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 27 33 134 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0419 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    27 17 33 170 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0429 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 27 6 170 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2228
    ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 17 6 134 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2238 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0414_1154 :
    rowColumnCheck integerGrams directData pair0414 1154 = true :=
  row_decoded_column integerGrams directData pair0414 pair1154 1154 pair_query1154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair1154 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0414
    pair1154 6 33 20 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0414.permutations pair_query1154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0414 pair1154 414 1154 44 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0414 pair_query1154 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 24 33 138 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0422 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 24 20 33 166 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0426 ordered_query1373 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 20 24 6 166 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2231 ordered_query1614
    mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 20 6 138 2 27 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2235 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) )) scalar056_06)

theorem coefficient_0415_0032 :
    rowColumnCheck integerGrams directData pair0415 32 = true :=
  row_decoded_column integerGrams directData pair0415 pair0032 32 pair_query0032.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0032 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0415 pair0032 6 34 0 32 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0415.permutations
    pair_query0032.permutations (row_hnum_of_cached_queries integerGrams directData pair0415 pair0032 415 32 168 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0415
    pair_query0032 holo_map168 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 32 34 140 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    32 0 34 36 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0434 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 32 6 36 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2278 ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 32 0 6 140 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2310 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) )) scalar063_04)

theorem coefficient_0415_0099 :
    rowColumnCheck integerGrams directData pair0415 99 = true :=
  row_decoded_column integerGrams directData pair0415 pair0099 99 pair_query0099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0415 pair0099 6 34 1 33 0 0 0 0 0 pair_query0415.permutations pair_query0099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0415 pair0099 415 99 168 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0099 holo_map168 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1
    33 34 132 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 33 1 34 44 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0435 ordered_query0101 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 1 33 6 44 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2279 ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 1 6 132 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2311 ordered_query0073 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0415_0161 :
    rowColumnCheck integerGrams directData pair0415 161 = true :=
  row_decoded_column integerGrams directData pair0415 pair0161 161 pair_query0161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0161 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0415 pair0161 6 34 2 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0415.permutations
    pair_query0161.permutations (row_hnum_of_cached_queries integerGrams directData pair0415 pair0161 415 161 168 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0415
    pair_query0161 holo_map168 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 30 34 4 1 12 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0404 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    30 2 34 172 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0432 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 30 6 172 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2280
    ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 2 6 4 1 16 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2308 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0642
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0415_0226 :
    rowColumnCheck integerGrams directData pair0415 226 = true :=
  row_decoded_column integerGrams directData pair0415 pair0226 226 pair_query0226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0226 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0415 pair0226 6 34 3 31 0 0 0 0 0 pair_query0415.permutations pair_query0226.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0415 pair0226 415 226 168 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0226 holo_map168 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    31 34 12 2 18 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 31 3 34 164 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0433 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0054
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 3 31 6 164 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2281 ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 3 6 12 2 13 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2309 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0415_0415 :
    rowColumnCheck integerGrams directData pair0415 415 = true :=
  row_decoded_column integerGrams directData pair0415 pair0415 415 pair_query0415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0415 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0415
    pair0415 6 34 6 34 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0415.permutations pair_query0415.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0415 pair0415 415 415 168 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0415 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 34 34 0 0 6 34 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 6
    34 168 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0436 ordered_query0436 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 6 34 6 168 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2284 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 34 6 6 0 0 34 6 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2312 ordered_query0408 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2284 (by decide +kernel) )) scalar063_06)

theorem coefficient_0415_0650 :
    rowColumnCheck integerGrams directData pair0415 650 = true :=
  row_decoded_column integerGrams directData pair0415 pair0650 650 pair_query0650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0650 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0415 pair0650 6 34 10 35 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0415.permutations
    pair_query0650.permutations (row_hnum_of_cached_queries integerGrams directData pair0415 pair0650 415 650 168 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0415
    pair_query0650 holo_map168 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 35 34 64 1 32 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0412 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1306 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 35 10 34 232 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0437 ordered_query0704 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 35 6 232 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2288 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 35 10 6 64 1 36 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2313 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1462 (by decide +kernel) )) scalar063_00)

theorem coefficient_0415_0869 :
    rowColumnCheck integerGrams directData pair0415 869 = true :=
  row_decoded_column integerGrams directData pair0415 pair0869 869 pair_query0869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0869 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0415 pair0869 6 34 14 36 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0415.permutations
    pair_query0869.permutations (row_hnum_of_cached_queries integerGrams directData pair0415 pair0869 415 869 168 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0415
    pair_query0869 holo_map168 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 36 34 68 1 22 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0416 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0916 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 36 14 34 236 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0438 ordered_query0972 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 14 36 6 236 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2292 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 36 14 6 68 1 26 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2314 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1072 (by decide +kernel) )) scalar063_00)

theorem coefficient_0415_0961 :
    rowColumnCheck integerGrams directData pair0415 961 = true :=
  row_decoded_column integerGrams directData pair0415 pair0961 961 pair_query0961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0961 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0415 pair0961 6 34 16 25 0 0 0 0 0 pair_query0415.permutations pair_query0961.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0415 pair0961 415 961 168 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0961 holo_map168 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    16 25 34 142 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0418 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 25 16 34 38 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0427 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 25 6 38 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2294 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 16 6 142 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2303 ordered_query1078 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0415_1012 :
    rowColumnCheck integerGrams directData pair0415 1012 = true :=
  row_decoded_column integerGrams directData pair0415 pair1012 1012 pair_query1012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair1012 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0415
    pair1012 6 34 17 26 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0415.permutations pair_query1012.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0415 pair1012 415 1012 168 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0415 pair_query1012 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 17 26 34 134 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0419 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 26 17 34 46 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0428 ordered_query1173 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 17 26 6 46 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2295 ordered_query1748
    mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 26 17 6 134 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2304 ordered_query1145 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0415_1058 :
    rowColumnCheck integerGrams directData pair0415 1058 = true :=
  row_decoded_column integerGrams directData pair0415 pair1058 1058 pair_query1058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair1058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0415 pair1058 6 34 18 23 0 0 0 0 0 pair_query0415.permutations pair_query1058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0415 pair1058 415 1058 168 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0415 pair_query1058 holo_map168 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    18 23 34 6 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0420 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 23 18 34 174 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0425 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 23 6 174 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2296 ordered_query1547 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 18 6 6 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2301 ordered_query1212 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0415_1107 :
    rowColumnCheck integerGrams directData pair0415 1107 = true :=
  row_decoded_column integerGrams directData pair0415 pair1107 1107 pair_query1107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair1107 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0415 pair1107 6 34 19 24 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0415.permutations
    pair_query1107.permutations (row_hnum_of_cached_queries integerGrams directData pair0415 pair1107 415 1107 168 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0415
    pair_query1107 holo_map168 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 19 24 34 14 3 3 14 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0421 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    24 19 34 166 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0426 ordered_query1307 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 19 24 6 166 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2297 ordered_query1614 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    24 19 6 14 3 17 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2302 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0316 (by decide +kernel) )) scalar063_02)

theorem coefficient_0415_1879 :
    rowColumnCheck integerGrams directData pair0415 1879 = true :=
  row_decoded_column integerGrams directData pair0415 pair1879 1879 pair_query1879.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair1879 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0415 pair1879 6 34 39 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0415.permutations
    pair_query1879.permutations (row_hnum_of_cached_queries integerGrams directData pair0415 pair1879 415 1879 168 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0415
    pair_query1879 holo_map168 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 46 34 5 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0441 ordered_query3116 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    46 39 34 173 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0448 ordered_query2647 mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 39 46 6 173 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2317
    ordered_query3088 mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 46 39 6 5 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2324 ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0415_2114 :
    rowColumnCheck integerGrams directData pair0415 2114 = true :=
  row_decoded_column integerGrams directData pair0415 pair2114 2114 pair_query2114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair2114 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0415 pair2114 6 34 49 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0415.permutations
    pair_query2114.permutations (row_hnum_of_cached_queries integerGrams directData pair0415 pair2114 415 2114 168 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0415
    pair_query2114 holo_map168 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49 56 34 21 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0451 ordered_query3786 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    56 49 34 189 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0458 ordered_query3317 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 49 56 6 189 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2327
    ordered_query3758 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 56 49 6 21 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2334 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0415_2249 :
    rowColumnCheck integerGrams directData pair0415 2249 = true :=
  row_decoded_column integerGrams directData pair0415 pair2249 2249 pair_query2249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair2249 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0415 pair2249 6 34 59 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0415.permutations
    pair_query2249.permutations (row_hnum_of_cached_queries integerGrams directData pair0415 pair2249 415 2249 168 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0415
    pair_query2249 holo_map168 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 59 66 34 20 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0461 ordered_query4456 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 66 59 34 188 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0468 ordered_query3987 First066Data.first066_mixed_map188
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 59 66 6 188 4 2 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2337 ordered_query4428 First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 66 59 6 20 2 7 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2344 ordered_query3959
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208 (by decide +kernel) )) scalar063_05)

theorem coefficient_0416_0167 :
    rowColumnCheck integerGrams directData pair0416 167 = true :=
  row_decoded_column integerGrams directData pair0416 pair0167 167 pair_query0167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0416 pair0167 6 35 2 36 0 0 0 0 0 pair_query0416.permutations pair_query0167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0416 pair0167 416 167 232 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0167 holo_map232 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    36 35 4 1 12 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0516 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 36 2 35 236 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0438 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 2 36 6 236 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2347 ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 2 6 4 1 26 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1042 (by decide +kernel) )) scalar065_10)

theorem coefficient_0416_0416 :
    rowColumnCheck integerGrams directData pair0416 416 = true :=
  row_decoded_column integerGrams directData pair0416 pair0416 416 pair_query0416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0416 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0416
    pair0416 6 35 6 35 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0416.permutations pair_query0416.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0416 pair0416 416 416 232 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0416 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 35 35 0 0 6 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0437 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 35 6
    35 232 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0437 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 35 6 232 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2351
    ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 6 6 0 0 35 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2380 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2351 (by decide +kernel) )) scalar056_13)

theorem coefficient_0416_0649 :
    rowColumnCheck integerGrams directData pair0416 649 = true :=
  row_decoded_column integerGrams directData pair0416 pair0649 649 pair_query0649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0649 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0416
    pair0649 6 35 10 34 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0416.permutations pair_query0649.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0416 pair0649 416 649 232 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0649
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 34 35 64 1 32 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0412 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    34 10 35 168 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0436 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 34 6 168 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2355 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 34 10 6 64 1 26 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2379 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1062 (by decide +kernel) )) scalar036_01)

theorem coefficient_0416_0758 :
    rowColumnCheck integerGrams directData pair0416 758 = true :=
  row_decoded_column integerGrams directData pair0416 pair0758 758 pair_query0758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0758 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0416 pair0758 6 35 12 32 0 0 0 0 0 pair_query0416.permutations pair_query0758.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0416 pair0758 416 758 232 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0758 holo_map232 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12
    32 35 204 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 32 12 35 36 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0434 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 32 6 36 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query2150
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 12 6 204 2 13 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2377 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )) scalar065_10)

theorem coefficient_0416_0813 :
    rowColumnCheck integerGrams directData pair0416 813 = true :=
  row_decoded_column integerGrams directData pair0416 pair0813 813 pair_query0813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0813 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0416 pair0813 6 35 13 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0416.permutations
    pair_query0813.permutations (row_hnum_of_cached_queries integerGrams directData pair0416 pair0813 416 813 232 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0416
    pair_query0813 holo_map232 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 33 35 196 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    33 13 35 44 3 3 6 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0435 ordered_query0906 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 13 33 6 44 3 12 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2358
    ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 13 6 196 2 13 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2378 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0416_0863 :
    rowColumnCheck integerGrams directData pair0416 863 = true :=
  row_decoded_column integerGrams directData pair0416 pair0863 863 pair_query0863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0416 pair0863 6 35 14 30 0 0 0 0 0 pair_query0416.permutations pair_query0863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0416 pair0863 416 863 232 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0863 holo_map232 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14
    30 35 68 1 22 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0886 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 30 14 35 172 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0432 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 30 6 172 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2359 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 14 6 68 1 16 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0416_0916 :
    rowColumnCheck integerGrams directData pair0416 916 = true :=
  row_decoded_column integerGrams directData pair0416 pair0916 916 pair_query0916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0916 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0416
    pair0916 6 35 15 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0416.permutations pair_query0916.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0416 pair0916 416 916 232 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0916
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 31 35 76 2 22 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0417 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    31 15 35 164 3 3 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0433 ordered_query1040 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 15 31 6 164 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2360
    ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 15 6 76 2 13 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2376 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0416_1064 :
    rowColumnCheck integerGrams directData pair0416 1064 = true :=
  row_decoded_column integerGrams directData pair0416 pair1064 1064 pair_query1064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair1064 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0416
    pair1064 6 35 18 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0416.permutations pair_query1064.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0416 pair1064 416 1064 232 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0416 pair_query1064
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 29 35 6 2 3 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0420 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 29 18 35 238 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0431 ordered_query1241 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 18 29 6 238 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2363 ordered_query1949
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 18 6 6 2 26 12 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2374 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) )) scalar056_06)

theorem coefficient_0416_1246 :
    rowColumnCheck integerGrams directData pair0416 1246 = true :=
  row_decoded_column integerGrams directData pair0416 pair1246 1246 pair_query1246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair1246 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0416 pair1246 6 35 22 25 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0416.permutations
    pair_query1246.permutations (row_hnum_of_cached_queries integerGrams directData pair0416 pair1246 416 1246 232 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0416
    pair_query1246 holo_map232 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 22 25 35 206 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0424 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    25 22 35 38 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0427 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 25 6 38 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2367
    ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 22 6 206 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2370 ordered_query1480 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0417_0166 :
    rowColumnCheck integerGrams directData pair0417 166 = true :=
  row_decoded_column integerGrams directData pair0417 pair0166 166 pair_query0166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0417 pair0166 6 36 2 35 0 0 0 0 0 pair_query0417.permutations pair_query0166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0417 pair0166 417 166 236 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0166 holo_map236 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    35 36 4 1 12 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0506 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 35 2 36 232 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0437 ordered_query0170 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 2 35 6 232 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2414 ordered_query2351 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 2 6 4 1 36 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2447 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1442 (by decide +kernel) )) scalar065_10)

theorem coefficient_0417_0417 :
    rowColumnCheck integerGrams directData pair0417 417 = true :=
  row_decoded_column integerGrams directData pair0417 pair0417 417 pair_query0417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0417 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0417
    pair0417 6 36 6 36 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0417.permutations pair_query0417.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0417 pair0417 417 417 236 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0417 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 36 36 0 0 6 36 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 36 6
    36 236 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0438 ordered_query0438 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 6 36 6 236 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2418
    ordered_query2418 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 36 6 6 0 0 36 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2448 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2418 (by decide +kernel) )) scalar056_13)

theorem coefficient_0417_0532 :
    rowColumnCheck integerGrams directData pair0417 532 = true :=
  row_decoded_column integerGrams directData pair0417 pair0532 532 pair_query0532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0532 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0417 pair0532 6 36 8 32 0 0 0 0 0 pair_query0417.permutations pair_query0532.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0417 pair0532 417 532 236 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0532 holo_map236 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8
    32 36 200 2 25 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 32 8 36 36 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0434 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 32 6 36 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2420 ordered_query2150
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 8 6 200 2 13 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2444 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0417_0591 :
    rowColumnCheck integerGrams directData pair0417 591 = true :=
  row_decoded_column integerGrams directData pair0417 pair0591 591 pair_query0591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0591 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0417
    pair0591 6 36 9 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0417.permutations pair_query0591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0417 pair0591 417 591 236 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0591
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 33 36 192 2 26 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0411 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 33 9 36 44 3 3 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0435 ordered_query0639 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 9 33 6 44 3 13 10 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2421 ordered_query2217 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 9 6 192 2 13 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2445 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) )) scalar056_06)

theorem coefficient_0417_0645 :
    rowColumnCheck integerGrams directData pair0417 645 = true :=
  row_decoded_column integerGrams directData pair0417 pair0645 645 pair_query0645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0645 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0417 pair0645 6 36 10 30 0 0 0 0 0 pair_query0417.permutations pair_query0645.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0417 pair0645 417 645 236 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0645 holo_map236 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10
    30 36 64 1 32 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1286 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 30 10 36 172 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0432 ordered_query0706 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 10 30 6 172 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2422 ordered_query2016 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 10 6 64 1 16 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2442 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0417_0702 :
    rowColumnCheck integerGrams directData pair0417 702 = true :=
  row_decoded_column integerGrams directData pair0417 pair0702 702 pair_query0702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0702 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0417 pair0702 6 36 11 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0417.permutations
    pair_query0702.permutations (row_hnum_of_cached_queries integerGrams directData pair0417 pair0702 417 702 236 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0417
    pair_query0702 holo_map236 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 31 36 72 2 26 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    31 11 36 164 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0433 ordered_query0773 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 11 31 6 164 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2423
    ordered_query2083 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 11 6 72 2 13 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2443 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0417_0867 :
    rowColumnCheck integerGrams directData pair0417 867 = true :=
  row_decoded_column integerGrams directData pair0417 pair0867 867 pair_query0867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0867 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0417
    pair0867 6 36 14 34 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0417.permutations pair_query0867.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0417 pair0867 417 867 236 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0867
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 34 36 68 1 22 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0416 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0906 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    34 14 36 168 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0436 ordered_query0974 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 14 34 6 168 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2426 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 34 14 6 68 1 36 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2446 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1472 (by decide +kernel) )) scalar036_01)

theorem coefficient_0417_1063 :
    rowColumnCheck integerGrams directData pair0417 1063 = true :=
  row_decoded_column integerGrams directData pair0417 pair1063 1063 pair_query1063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair1063 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0417 pair1063 6 36 18 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0417.permutations
    pair_query1063.permutations (row_hnum_of_cached_queries integerGrams directData pair0417 pair1063 417 1063 236 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0417
    pair_query1063 holo_map236 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 28 36 6 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0420 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    28 18 36 234 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0430 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 28 6 234 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2430 ordered_query1882 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    28 18 6 6 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2440 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0768 (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
