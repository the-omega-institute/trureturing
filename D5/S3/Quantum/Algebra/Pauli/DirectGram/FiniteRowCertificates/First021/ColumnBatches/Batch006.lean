/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch006.coefficient_1233_1536
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1233_1536 :
    rowColumnCheck integerGrams directData pair1233 1536 = true :=
  row_decoded_column integerGrams directData pair1233 pair1536 1536 pair_query1536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1233 pair1536 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1233 pair1536 21 57 28 66 0 0 0 0 0 pair_query1233.permutations pair_query1536.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1233 pair1536 1233 1536 86 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1233 pair_query1536 holo_map086 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28
    66 57 32 1 35 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1419 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 66 28 57 118 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1473 ordered_query1933 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 28 66 21 118 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3847 ordered_query4443
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 66 28 21 32 1 9 25 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3885 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0385 (by decide +kernel) )) scalar065_10)

theorem coefficient_1233_1780 :
    rowColumnCheck integerGrams directData pair1233 1780 = true :=
  row_decoded_column integerGrams directData pair1233 pair1780 1780 pair_query1780.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1233 pair1780 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1233 pair1780 21 57 35 65 0 0 0 0 0 pair_query1233.permutations pair_query1780.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1233 pair1780 1233 1780 86 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1233 pair_query1780 holo_map086 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35
    65 57 34 1 25 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1019 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 65 35 57 116 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1472 ordered_query2402 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 35 65 21 116 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3854 ordered_query4376
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 65 35 21 34 1 9 35 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3884 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0395 (by decide +kernel) )) scalar065_10)

theorem coefficient_1233_1965 :
    rowColumnCheck integerGrams directData pair1233 1965 = true :=
  row_decoded_column integerGrams directData pair1233 pair1965 1965 pair_query1965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1233 pair1965 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1233 pair1965 21 57 42 54 0 0 0 0 0 pair_query1233.permutations pair_query1965.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1233 pair1965 1233 1965 86 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1233 pair_query1965 holo_map086 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    42 54 57 3 2 6 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1449 ordered_query3675 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 54 42 57 85 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1461 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 54 21 85 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3861 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 54 42 21 3 2 24 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3873 ordered_query2835
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )) scalar065_10)

theorem coefficient_1233_2010 :
    rowColumnCheck integerGrams directData pair1233 2010 = true :=
  row_decoded_column integerGrams directData pair1233 pair2010 2010 pair_query2010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1233 pair2010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1233 pair2010 21 57 44 52 0 0 0 0 0 pair_query1233.permutations pair_query2010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1233 pair2010 1233 2010 86 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1233 pair_query2010 holo_map086 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    44 52 57 69 2 5 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1451 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 52 44 57 19 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1459 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 44 52 21 19 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3863 ordered_query3505
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 44 21 69 2 24 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3871 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )) scalar065_10)

theorem coefficient_1234_0622 :
    rowColumnCheck integerGrams directData pair1234 622 = true :=
  row_decoded_column integerGrams directData pair1234 pair0622 622 pair_query0622.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1234 pair0622 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1234
    pair0622 21 58 9 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1234.permutations pair_query0622.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1234 pair0622 1234 622 94 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1234 pair_query0622 holo_map094
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 64 58 10 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1416 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 64 9 58 84 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1471 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 64 21 84 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3895
    ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 9 21 10 2 7 3 28 1
    1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3950 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0199
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1234_1048 :
    rowColumnCheck integerGrams directData pair1234 1048 = true :=
  row_decoded_column integerGrams directData pair1234 pair1048 1048 pair_query1048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1234 pair1048 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1234
    pair1048 21 58 17 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1234.permutations pair_query1048.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1234 pair1048 1234 1048 94 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1234 pair_query1048 holo_map094
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 62 58 76 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1424 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 62 17 58 18 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1469 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 62 21 18 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3903
    ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 17 21 76 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3948 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1234_1234 :
    rowColumnCheck integerGrams directData pair1234 1234 = true :=
  row_decoded_column integerGrams directData pair1234 pair1234 1234 pair_query1234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1234 pair1234 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1234
    pair1234 21 58 21 58 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1234.permutations pair_query1234.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1234 pair1234 1234 1234 94 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1234 pair_query1234 holo_map094
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 58 58 0 0 21 58 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1465 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 58
    21 58 94 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1465 ordered_query1465 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 21 58 21 94 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3907
    ordered_query3907 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 21 21 0 0 58 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3944 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3907 (by decide +kernel) )) scalar036_04)

theorem coefficient_1235_0679 :
    rowColumnCheck integerGrams directData pair1235 679 = true :=
  row_decoded_column integerGrams directData pair1235 pair0679 679 pair_query0679.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1235 pair0679 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1235
    pair0679 21 59 10 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1235.permutations pair_query0679.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1235 pair0679 1235 679 222 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1235 pair_query0679 holo_map222
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 64 59 138 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1417 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 64 10 59 84 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1471 ordered_query0729 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 64 21 84 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3963
    ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 10 21 138 2 7 3 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4017 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0199
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1235_1097 :
    rowColumnCheck integerGrams directData pair1235 1097 = true :=
  row_decoded_column integerGrams directData pair1235 pair1097 1097 pair_query1097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1235 pair1097 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1235
    pair1097 21 59 18 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1235.permutations pair_query1097.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1235 pair1097 1235 1097 222 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1235 pair_query1097 holo_map222
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 62 59 204 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1425 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 62 18 59 18 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1469 ordered_query1265 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 18 62 21 18 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3971
    ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 18 21 204 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4015 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1235_1235 :
    rowColumnCheck integerGrams directData pair1235 1235 = true :=
  row_decoded_column integerGrams directData pair1235 pair1235 1235 pair_query1235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1235 pair1235 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1235
    pair1235 21 59 21 59 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1235.permutations pair_query1235.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1235 pair1235 1235 1235 222 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1235 pair_query1235 holo_map222
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 59 59 0 0 21 59 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 59
    21 59 222 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1466 ordered_query1466 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 21 59 21 222 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3974
    ordered_query3974 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 21 21 0 0 59 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4012 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3974 (by decide +kernel) )) scalar036_04)

theorem coefficient_1236_0735 :
    rowColumnCheck integerGrams directData pair1236 735 = true :=
  row_decoded_column integerGrams directData pair1236 pair0735 735 pair_query0735.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1236 pair0735 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1236
    pair0735 21 60 11 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1236.permutations pair_query0735.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1236 pair0735 1236 735 214 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1236 pair_query0735 holo_map214
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 64 60 130 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1418 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 64 11 60 84 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1471 ordered_query0797 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 11 64 21 84 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4031
    ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 11 21 130 2 7 3 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4084 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0199
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1236_1145 :
    rowColumnCheck integerGrams directData pair1236 1145 = true :=
  row_decoded_column integerGrams directData pair1236 pair1145 1145 pair_query1145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1236 pair1145 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1236
    pair1145 21 60 19 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1236.permutations pair_query1145.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1236 pair1145 1236 1145 214 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1236 pair_query1145 holo_map214
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 62 60 196 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1426 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 62 19 60 18 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1469 ordered_query1333 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 19 62 21 18 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4039
    ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 19 21 196 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4082 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1236_1236 :
    rowColumnCheck integerGrams directData pair1236 1236 = true :=
  row_decoded_column integerGrams directData pair1236 pair1236 1236 pair_query1236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1236 pair1236 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1236
    pair1236 21 60 21 60 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1236.permutations pair_query1236.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1236 pair1236 1236 1236 214 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1236 pair_query1236 holo_map214
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 60 60 0 0 21 60 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 60
    21 60 214 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1467 ordered_query1467 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 21 60 21 214 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4041
    ordered_query4041 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 21 21 0 0 60 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4080 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4041 (by decide +kernel) )) scalar036_04)

theorem coefficient_1237_0790 :
    rowColumnCheck integerGrams directData pair1237 790 = true :=
  row_decoded_column integerGrams directData pair1237 pair0790 790 pair_query0790.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair0790 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1237 pair0790 21 61 12 64 0 0 0 0 0 pair_query1237.permutations pair_query0790.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1237 pair0790 1237 790 82 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1237 pair_query0790 holo_map082 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    12 64 61 6 2 18 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 64 12 61 84 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1471 ordered_query0865 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 64 21 84 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4099 ordered_query4309
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 64 12 21 6 2 7 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4151 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_1237_0999 :
    rowColumnCheck integerGrams directData pair1237 999 = true :=
  row_decoded_column integerGrams directData pair1237 pair0999 999 pair_query0999.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair0999 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1237 pair0999 21 61 16 63 0 0 0 0 0 pair_query1237.permutations pair_query0999.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1237 pair0999 1237 999 82 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1237 pair_query0999 holo_map082 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    16 63 61 68 1 14 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0599 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 63 16 61 22 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1470 ordered_query1133 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 16 63 21 22 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4103 ordered_query4242
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 16 21 68 1 29 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4150 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1237_1192 :
    rowColumnCheck integerGrams directData pair1237 1192 = true :=
  row_decoded_column integerGrams directData pair1237 pair1192 1192 pair_query1192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair1192 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1237
    pair1192 21 61 20 62 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1237.permutations pair_query1192.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1237 pair1192 1237 1192 82 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1237 pair_query1192
    holo_map082 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 62 61 64 1 24 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1427 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0989 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    62 20 61 18 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1469 ordered_query1401 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 20 62 21 18 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4107 ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 62 20 21 64 1 39 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4149 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1594 (by decide +kernel) )) scalar036_01)

theorem coefficient_1237_1237 :
    rowColumnCheck integerGrams directData pair1237 1237 = true :=
  row_decoded_column integerGrams directData pair1237 pair1237 1237 pair_query1237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair1237 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1237
    pair1237 21 61 21 61 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1237.permutations pair_query1237.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1237 pair1237 1237 1237 82 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1237 pair_query1237 holo_map082
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 61 61 0 0 21 61 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1468 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 61
    21 61 82 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1468 ordered_query1468 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 21 61 21 82 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4108 ordered_query4108 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 21 21 0 0 61 21 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4148 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4108 (by decide +kernel) )) scalar056_13)

theorem coefficient_1237_1278 :
    rowColumnCheck integerGrams directData pair1237 1278 = true :=
  row_decoded_column integerGrams directData pair1237 pair1278 1278 pair_query1278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair1278 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1237 pair1278 21 61 22 57 0 0 0 0 0 pair_query1237.permutations pair_query1278.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1237 pair1278 1237 1278 82 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1237 pair_query1278 holo_map082 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    22 57 61 4 1 24 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0969 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 57 22 61 86 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1464 ordered_query1535 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 22 57 21 86 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4109 ordered_query3840
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 22 21 4 1 19 34 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4144 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0794 (by decide +kernel) )) scalar065_10)

theorem coefficient_1237_1574 :
    rowColumnCheck integerGrams directData pair1237 1574 = true :=
  row_decoded_column integerGrams directData pair1237 pair1574 1574 pair_query1574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair1574 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1237 pair1574 21 61 29 66 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1237.permutations
    pair_query1574.permutations (row_hnum_of_cached_queries integerGrams directData pair1237 pair1574 1237 1574 82 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1237
    pair_query1574 holo_map082 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 29 66 61 36 2 26 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1436 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 66 29 61 118 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1473 ordered_query2004 First066Data.first066_mixed_map118
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 29 66 21 118 3 9 13 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4116 ordered_query4443 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 66 29 21 36 2 7 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4153 ordered_query1964
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_02)

theorem coefficient_1237_1811 :
    rowColumnCheck integerGrams directData pair1237 1811 = true :=
  row_decoded_column integerGrams directData pair1237 pair1811 1811 pair_query1811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair1811 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1237
    pair1811 21 61 36 65 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1237.permutations pair_query1811.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1237 pair1811 1237 1811 82 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1237 pair_query1811 holo_map082
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36 65 61 38 2 22 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1443 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 65 36 61 116 3 6 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1472 ordered_query2473 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 36 65 21 116 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4123
    ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 65 36 21 38 2 7 27 28
    1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4152 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1237_1989 :
    rowColumnCheck integerGrams directData pair1237 1989 = true :=
  row_decoded_column integerGrams directData pair1237 pair1989 1989 pair_query1989.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair1989 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1237
    pair1989 21 61 43 54 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1237.permutations pair_query1989.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1237 pair1989 1237 1989 82 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1237 pair_query1989
    holo_map082 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 43 54 61 7 3 3 15 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1450 ordered_query3679 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    54 43 61 85 2 5 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1461 ordered_query2942 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 43 54 21 85 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4130
    ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 54 43 21 7 3 16 10 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4141 ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1237_2011 :
    rowColumnCheck integerGrams directData pair1237 2011 = true :=
  row_decoded_column integerGrams directData pair1237 pair2011 2011 pair_query2011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1237 pair2011 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1237 pair2011 21 61 44 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1237.permutations
    pair_query2011.permutations (row_hnum_of_cached_queries integerGrams directData pair1237 pair2011 1237 2011 82 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1237
    pair_query2011 holo_map082 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 53 61 69 2 5 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1451 ordered_query3612 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    53 44 61 23 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1460 ordered_query3009 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 44 53 21 23 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4131
    ordered_query3572 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 53 44 21 69 2 26 14 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4140 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1238_0064 :
    rowColumnCheck integerGrams directData pair1238 64 = true :=
  row_decoded_column integerGrams directData pair1238 pair0064 64 pair_query0064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair0064 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1238 pair0064 21 62 0 64 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1238.permutations
    pair_query0064.permutations (row_hnum_of_cached_queries integerGrams directData pair1238 pair0064 1238 64 18 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1238
    pair_query0064 holo_map018 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 64 62 70 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1407 ordered_query4350 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    64 0 62 84 2 5 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1471 ordered_query0062 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 64 21 84 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4154 ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 64 0 21 70 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4218 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_1238_0993 :
    rowColumnCheck integerGrams directData pair1238 993 = true :=
  row_decoded_column integerGrams directData pair1238 pair0993 993 pair_query0993.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair0993 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1238 pair0993 21 62 16 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1238.permutations
    pair_query0993.permutations (row_hnum_of_cached_queries integerGrams directData pair1238 pair0993 1238 993 18 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1238
    pair_query0993 holo_map018 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 57 62 68 1 14 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1423 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0569 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    57 16 62 86 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1464 ordered_query1134 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 16 57 21 86 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query4170 ordered_query3840 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 57 16 21 68 1 19 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4211 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0764 (by decide +kernel) )) scalar063_03)

theorem coefficient_1238_1044 :
    rowColumnCheck integerGrams directData pair1238 1044 = true :=
  row_decoded_column integerGrams directData pair1238 pair1044 1044 pair_query1044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1044 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1238 pair1044 21 62 17 58 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1238.permutations
    pair_query1044.permutations (row_hnum_of_cached_queries integerGrams directData pair1238 pair1044 1238 1044 18 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1238
    pair_query1044 holo_map018 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 58 62 76 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1424 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    58 17 62 94 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1465 ordered_query1201 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 17 58 21 94 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4171
    ordered_query3907 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 17 21 76 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4212 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1238_1094 :
    rowColumnCheck integerGrams directData pair1238 1094 = true :=
  row_decoded_column integerGrams directData pair1238 pair1094 1094 pair_query1094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1094 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1238 pair1094 21 62 18 59 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1238.permutations
    pair_query1094.permutations (row_hnum_of_cached_queries integerGrams directData pair1238 pair1094 1238 1094 18 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1238
    pair_query1094 holo_map018 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 59 62 204 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1425 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    59 18 62 222 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1466 ordered_query1268 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 18 59 21 222 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4172
    ordered_query3974 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 18 21 204 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4213 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1238_1143 :
    rowColumnCheck integerGrams directData pair1238 1143 = true :=
  row_decoded_column integerGrams directData pair1238 pair1143 1143 pair_query1143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1143 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1238 pair1143 21 62 19 60 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1238.permutations
    pair_query1143.permutations (row_hnum_of_cached_queries integerGrams directData pair1238 pair1143 1238 1143 18 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1238
    pair_query1143 holo_map018 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 60 62 196 2 11 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1426 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    60 19 62 214 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1467 ordered_query1335 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 19 60 21 214 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4173
    ordered_query4041 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 19 21 196 2 16 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4214 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0450
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1238_1191 :
    rowColumnCheck integerGrams directData pair1238 1191 = true :=
  row_decoded_column integerGrams directData pair1238 pair1191 1191 pair_query1191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1191 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1238 pair1191 21 62 20 61 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1238.permutations
    pair_query1191.permutations (row_hnum_of_cached_queries integerGrams directData pair1238 pair1191 1238 1191 18 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1238
    pair_query1191 holo_map018 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 61 62 64 1 24 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1427 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0999 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 61 20 62 82 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1468 ordered_query1402
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 20 61 21 82 3 9 10 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4174 ordered_query4108 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 20 21 64 1 29 34 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4215 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1194 (by decide +kernel) )) scalar063_00)

theorem coefficient_1238_1238 :
    rowColumnCheck integerGrams directData pair1238 1238 = true :=
  row_decoded_column integerGrams directData pair1238 pair1238 1238 pair_query1238.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1238 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1238
    pair1238 21 62 21 62 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1238.permutations pair_query1238.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1238 pair1238 1238 1238 18 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1238 pair_query1238 holo_map018
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 62 62 0 0 21 62 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1469 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 62
    21 62 18 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1469 ordered_query1469 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 21 62 21 18 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4175 ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 62 21 21 0 0 62 21 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4216 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4175 (by decide +kernel) )) scalar063_06)

theorem coefficient_1238_1284 :
    rowColumnCheck integerGrams directData pair1238 1284 = true :=
  row_decoded_column integerGrams directData pair1238 pair1284 1284 pair_query1284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1284 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1238 pair1284 21 62 22 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1238.permutations
    pair_query1284.permutations (row_hnum_of_cached_queries integerGrams directData pair1238 pair1284 1238 1284 18 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1238
    pair_query1284 holo_map018 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 63 62 4 1 24 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1429 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0999 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    63 22 62 22 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1470 ordered_query1536 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 22 63 21 22 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query4176 ordered_query4242 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 63 22 21 4 1 29 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4217 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1194 (by decide +kernel) )) scalar063_00)

theorem coefficient_1238_1331 :
    rowColumnCheck integerGrams directData pair1238 1331 = true :=
  row_decoded_column integerGrams directData pair1238 pair1331 1331 pair_query1331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1331 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1238 pair1331 21 62 23 66 0 0 0 0 0 pair_query1238.permutations pair_query1331.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1238 pair1331 1238 1331 18 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1238 pair_query1331 holo_map018 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 23
    66 62 100 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1430 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 66 23 62 118 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1473 ordered_query1603 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 23 66 21 118 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4177 ordered_query4443
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 66 23 21 100 2 7 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4220 ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_1238_1610 :
    rowColumnCheck integerGrams directData pair1238 1610 = true :=
  row_decoded_column integerGrams directData pair1238 pair1610 1610 pair_query1610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1610 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1238 pair1610 21 62 30 65 0 0 0 0 0 pair_query1238.permutations pair_query1610.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1238 pair1610 1238 1610 18 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1238 pair_query1610 holo_map018 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 30
    65 62 102 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query4417 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 65 30 62 116 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1472 ordered_query2072 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 30 65 21 116 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4184 ordered_query4376
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 65 30 21 102 2 7 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4219 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_1238_1830 :
    rowColumnCheck integerGrams directData pair1238 1830 = true :=
  row_decoded_column integerGrams directData pair1238 pair1830 1830 pair_query1830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair1830 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1238 pair1830 21 62 37 54 0 0 0 0 0 pair_query1238.permutations pair_query1830.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1238 pair1830 1238 1830 18 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1238 pair_query1830 holo_map018 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 37 54 62 71 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1444 ordered_query3680 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 54 37 62 85 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1461 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 54 21 85 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4191 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 54 37 21 71 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4208 ordered_query2500 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_1238_2005 :
    rowColumnCheck integerGrams directData pair1238 2005 = true :=
  row_decoded_column integerGrams directData pair1238 pair2005 2005 pair_query2005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair2005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1238 pair2005 21 62 44 47 0 0 0 0 0 pair_query1238.permutations pair_query2005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1238 pair2005 1238 2005 18 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1238 pair_query2005 holo_map018 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 44 47 62 69 2 5 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1451 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 47 44 62 87 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1454 ordered_query3010 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 44 47 21 87 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4198 ordered_query3170 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 44 21 69 2 25 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4201 ordered_query2969 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )) scalar065_10)

theorem coefficient_1238_2036 :
    rowColumnCheck integerGrams directData pair1238 2036 = true :=
  row_decoded_column integerGrams directData pair1238 pair2036 2036 pair_query2036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair2036 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1238 pair2036 21 62 45 56 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1238.permutations
    pair_query2036.permutations (row_hnum_of_cached_queries integerGrams directData pair1238 pair2036 1238 2036 18 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1238
    pair_query2036 holo_map018 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 45 56 62 101 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1452 ordered_query3814 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 56 45 62 119 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1463 ordered_query3077 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 45 56 21 119 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4199 ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    56 45 21 101 3 16 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4210 ordered_query3036 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_02)

theorem coefficient_1238_2056 :
    rowColumnCheck integerGrams directData pair1238 2056 = true :=
  row_decoded_column integerGrams directData pair1238 pair2056 2056 pair_query2056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1238 pair2056 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1238
    pair2056 21 62 46 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1238.permutations pair_query2056.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1238 pair2056 1238 2056 18 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1238 pair_query2056 holo_map018
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 46 55 62 103 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1453 ordered_query3747 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 55 46 62 117 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1462 ordered_query3144 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 46 55 21 117 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4200
    ordered_query3706 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 55 46 21 103 3 16 13
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4209 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1239_0322 :
    rowColumnCheck integerGrams directData pair1239 322 = true :=
  row_decoded_column integerGrams directData pair1239 pair0322 322 pair_query0322.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair0322 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1239 pair0322 21 63 4 64 0 0 0 0 0 pair_query1239.permutations pair_query0322.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1239 pair0322 1239 322 22 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1239 pair_query0322 holo_map022 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 4 64
    63 66 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query4351 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 64 4 63 84 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1471 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 64 21 84 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4225 ordered_query4309
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 64 4 21 66 2 7 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4285 ordered_query0289 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_1239_0997 :
    rowColumnCheck integerGrams directData pair1239 997 = true :=
  row_decoded_column integerGrams directData pair1239 pair0997 997 pair_query0997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair0997 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1239 pair0997 21 63 16 61 0 0 0 0 0 pair_query1239.permutations pair_query0997.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1239 pair0997 1239 997 22 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1239 pair_query0997 holo_map022 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16
    61 63 68 1 14 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0589 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 61 16 63 82 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1468 ordered_query1135 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 16 61 21 82 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4237 ordered_query4108
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 16 21 68 1 39 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4282 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1239_1187 :
    rowColumnCheck integerGrams directData pair1239 1187 = true :=
  row_decoded_column integerGrams directData pair1239 pair1187 1187 pair_query1187.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair1187 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1239 pair1187 21 63 20 57 0 0 0 0 0 pair_query1239.permutations pair_query1187.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1239 pair1187 1239 1187 22 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1239 pair_query1187 holo_map022 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20
    57 63 64 1 24 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0969 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 57 20 63 86 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1464 ordered_query1403 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 20 57 21 86 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4241 ordered_query3840
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 20 21 64 1 19 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4278 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0794 (by decide +kernel) )) scalar065_10)

theorem coefficient_1239_1239 :
    rowColumnCheck integerGrams directData pair1239 1239 = true :=
  row_decoded_column integerGrams directData pair1239 pair1239 1239 pair_query1239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair1239 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1239
    pair1239 21 63 21 63 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1239.permutations pair_query1239.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1239 pair1239 1239 1239 22 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1239 pair_query1239 holo_map022
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 63 63 0 0 21 63 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 63
    21 63 22 3 3 3 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1470 ordered_query1470 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 21 63 21 22 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4242 ordered_query4242 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 63 21 21 0 0 63 21 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4284 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4242 (by decide +kernel) )) scalar056_13)

theorem coefficient_1239_1283 :
    rowColumnCheck integerGrams directData pair1239 1283 = true :=
  row_decoded_column integerGrams directData pair1239 pair1283 1283 pair_query1283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair1283 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1239
    pair1283 21 63 22 62 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1239.permutations pair_query1283.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1239 pair1283 1239 1283 22 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1239 pair_query1283 holo_map022
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 62 63 4 1 24 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1429 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0989 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 62 22 63 18 2 6 7 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1469 ordered_query1537 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 22 62 21 18 2 16 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4243
    ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 22 21 4 1 39 34 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4283 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1594
    (by decide +kernel) )) scalar036_01)

theorem coefficient_1239_1497 :
    rowColumnCheck integerGrams directData pair1239 1497 = true :=
  row_decoded_column integerGrams directData pair1239 pair1497 1497 pair_query1497.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair1497 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1239
    pair1497 21 63 27 66 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1239.permutations pair_query1497.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1239 pair1497 1239 1497 22 3 3 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1239 pair_query1497 holo_map022
    holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 27 66 63 96 2 26 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1434 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0744 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 66
    27 63 118 3 5 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1473 ordered_query1872 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 27 66 21 118 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4248 ordered_query4443 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 66 27 21 96 2 7 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4287 ordered_query1830 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0219 (by decide +kernel) )) scalar056_06)

theorem coefficient_1239_1748 :
    rowColumnCheck integerGrams directData pair1239 1748 = true :=
  row_decoded_column integerGrams directData pair1239 pair1748 1748 pair_query1748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair1748 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1239 pair1748 21 63 34 65 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1239.permutations
    pair_query1748.permutations (row_hnum_of_cached_queries integerGrams directData pair1239 pair1748 1239 1748 22 3 3 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1239
    pair_query1748 holo_map022 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 34 65 63 98 2 22 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1441 ordered_query4418 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    65 34 63 116 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1472 ordered_query2341 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 34 65 21 116 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4255 ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 65 34 21 98 2 7 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4286 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) )) scalar056_02)

theorem coefficient_1239_1940 :
    rowColumnCheck integerGrams directData pair1239 1940 = true :=
  row_decoded_column integerGrams directData pair1239 pair1940 1940 pair_query1940.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair1940 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1239 pair1940 21 63 41 54 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1239.permutations
    pair_query1940.permutations (row_hnum_of_cached_queries integerGrams directData pair1239 pair1940 1239 1940 22 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1239
    pair_query1940 holo_map022 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 41 54 63 67 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1448 ordered_query3681 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    54 41 63 85 2 5 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1461 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 54 21 85 2 27 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4262
    ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 54 41 21 67 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4275 ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1239_2009 :
    rowColumnCheck integerGrams directData pair1239 2009 = true :=
  row_decoded_column integerGrams directData pair1239 pair2009 2009 pair_query2009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1239 pair2009 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1239
    pair2009 21 63 44 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1239.permutations pair_query2009.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1239 pair2009 1239 2009 22 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1239 pair_query2009 holo_map022
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 51 63 69 2 5 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1451 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 51 44 63 83 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1458 ordered_query3011 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 44 51 21 83 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4265 ordered_query3438
    mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 44 21 69 2 27 14 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4272 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0770 (by decide +kernel) )) scalar056_06)

theorem coefficient_1240_0062 :
    rowColumnCheck integerGrams directData pair1240 62 = true :=
  row_decoded_column integerGrams directData pair1240 pair0062 62 pair_query0062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair0062 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1240 pair0062 21 64 0 62 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1240.permutations
    pair_query0062.permutations (row_hnum_of_cached_queries integerGrams directData pair1240 pair0062 1240 62 84 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1240
    pair_query0062 holo_map084 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 62 64 70 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1407 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    62 0 64 18 2 6 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1469 ordered_query0064 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 0 62 21 18 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4288 ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 62 0 21 70 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4350 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_1240_0321 :
    rowColumnCheck integerGrams directData pair1240 321 = true :=
  row_decoded_column integerGrams directData pair1240 pair0321 321 pair_query0321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair0321 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1240 pair0321 21 64 4 63 0 0 0 0 0 pair_query1240.permutations pair_query0321.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1240 pair0321 1240 321 84 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1240 pair_query0321 holo_map084 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    4 63 64 66 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query4285 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 63 4 64 22 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1470 ordered_query0332 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 4 63 21 22 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4292 ordered_query4242
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 63 4 21 66 2 16 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4351 ordered_query0289 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_1240_0557 :
    rowColumnCheck integerGrams directData pair1240 557 = true :=
  row_decoded_column integerGrams directData pair1240 pair0557 557 pair_query0557.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair0557 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1240 pair0557 21 64 8 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1240.permutations
    pair_query0557.permutations (row_hnum_of_cached_queries integerGrams directData pair1240 pair0557 1240 557 84 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1240
    pair_query0557 holo_map084 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 8 57 64 2 1 15 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1415 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0609 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 57 8 64 86 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1464 ordered_query0600 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 8 57 21 86 3 11 7 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4296 ordered_query3840 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 57 8 21 2 1 19 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4345 ordered_query0557 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0765 (by decide +kernel) )) scalar063_03)

theorem coefficient_1240_0616 :
    rowColumnCheck integerGrams directData pair1240 616 = true :=
  row_decoded_column integerGrams directData pair1240 pair0616 616 pair_query0616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair0616 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1240 pair0616 21 64 9 58 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1240.permutations
    pair_query0616.permutations (row_hnum_of_cached_queries integerGrams directData pair1240 pair0616 1240 616 84 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1240
    pair_query0616 holo_map084 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 58 64 10 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1416 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    58 9 64 94 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1465 ordered_query0667 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 9 58 21 94 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4297
    ordered_query3907 mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 9 21 10 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4346 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1240_0674 :
    rowColumnCheck integerGrams directData pair1240 674 = true :=
  row_decoded_column integerGrams directData pair1240 pair0674 674 pair_query0674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair0674 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1240 pair0674 21 64 10 59 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1240.permutations
    pair_query0674.permutations (row_hnum_of_cached_queries integerGrams directData pair1240 pair0674 1240 674 84 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1240
    pair_query0674 holo_map084 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 59 64 138 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1417 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    59 10 64 222 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1466 ordered_query0734 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 10 59 21 222 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4298
    ordered_query3974 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 10 21 138 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4347 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1240_0731 :
    rowColumnCheck integerGrams directData pair1240 731 = true :=
  row_decoded_column integerGrams directData pair1240 pair0731 731 pair_query0731.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair0731 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1240 pair0731 21 64 11 60 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1240.permutations
    pair_query0731.permutations (row_hnum_of_cached_queries integerGrams directData pair1240 pair0731 1240 731 84 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1240
    pair_query0731 holo_map084 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 60 64 130 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1418 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    60 11 64 214 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1467 ordered_query0801 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 11 60 21 214 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4299
    ordered_query4041 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 11 21 130 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4348 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1240_0787 :
    rowColumnCheck integerGrams directData pair1240 787 = true :=
  row_decoded_column integerGrams directData pair1240 pair0787 787 pair_query0787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair0787 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1240 pair0787 21 64 12 61 0 0 0 0 0 pair_query1240.permutations pair_query0787.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1240 pair0787 1240 787 84 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1240 pair_query0787 holo_map084 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    12 61 64 6 2 18 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 61 12 64 82 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1468 ordered_query0868 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 12 61 21 82 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4300 ordered_query4108
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 61 12 21 6 2 16 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4349 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_1240_1240 :
    rowColumnCheck integerGrams directData pair1240 1240 = true :=
  row_decoded_column integerGrams directData pair1240 pair1240 1240 pair_query1240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair1240 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1240
    pair1240 21 64 21 64 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1240.permutations pair_query1240.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1240 pair1240 1240 1240 84 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1240 pair_query1240 holo_map084
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 64 64 0 0 21 64 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 64
    21 64 84 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1471 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 64 21 84 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4309 ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 64 21 21 0 0 64 21 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4352 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4309 (by decide +kernel) )) scalar063_06)

theorem coefficient_1240_1535 :
    rowColumnCheck integerGrams directData pair1240 1535 = true :=
  row_decoded_column integerGrams directData pair1240 pair1535 1535 pair_query1535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair1535 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1240 pair1535 21 64 28 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1240.permutations
    pair_query1535.permutations (row_hnum_of_cached_queries integerGrams directData pair1240 pair1535 1240 1535 84 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1240
    pair_query1535 holo_map084 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28 65 64 32 1 35 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1435 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1429 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 65 28 64 116 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1472 ordered_query1940
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 28 65 21 116 3 13 12 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4316 ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 28 21 32 1 39 25 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4353 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1585 (by decide +kernel) )) scalar063_00)

theorem coefficient_1240_1781 :
    rowColumnCheck integerGrams directData pair1240 1781 = true :=
  row_decoded_column integerGrams directData pair1240 pair1781 1781 pair_query1781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair1781 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1240 pair1781 21 64 35 66 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1240.permutations
    pair_query1781.permutations (row_hnum_of_cached_queries integerGrams directData pair1240 pair1781 1240 1781 84 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1240
    pair_query1781 holo_map084 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35 66 64 34 1 25 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1442 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1039 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 66 35 64 118 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1473 ordered_query2409
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 35 66 21 118 3 12 13 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4323 ordered_query4443 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 66 35 21 34 1 29 35 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query4354 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1195 (by decide +kernel) )) scalar063_00)

theorem coefficient_1240_1828 :
    rowColumnCheck integerGrams directData pair1240 1828 = true :=
  row_decoded_column integerGrams directData pair1240 pair1828 1828 pair_query1828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair1828 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1240 pair1828 21 64 37 52 0 0 0 0 0 pair_query1240.permutations pair_query1828.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1240 pair1828 1240 1828 84 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1240 pair_query1828 holo_map084 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 37 52 64 71 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1444 ordered_query3548 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 52 37 64 19 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1459 ordered_query2543 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 52 21 19 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4325 ordered_query3505
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 52 37 21 71 3 17 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4340 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_1240_1939 :
    rowColumnCheck integerGrams directData pair1240 1939 = true :=
  row_decoded_column integerGrams directData pair1240 pair1939 1939 pair_query1939.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair1939 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1240
    pair1939 21 64 41 53 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1240.permutations pair_query1939.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1240 pair1939 1240 1939 84 2 5 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1240 pair_query1939 holo_map084
    holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 41 53 64 67 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1448 ordered_query3615 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 53 41 64 23 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1460 ordered_query2811 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 41 53 21 23 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4329 ordered_query3572
    mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 53 41 21 67 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4341 ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1240_1958 :
    rowColumnCheck integerGrams directData pair1240 1958 = true :=
  row_decoded_column integerGrams directData pair1240 pair1958 1958 pair_query1958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair1958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1240 pair1958 21 64 42 47 0 0 0 0 0 pair_query1240.permutations pair_query1958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1240 pair1958 1240 1958 84 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1240 pair_query1958 holo_map084 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 42 47 64 3 2 6 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1449 ordered_query3213 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 47 42 64 87 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1454 ordered_query2878 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 42 47 21 87 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4330 ordered_query3170 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 47 42 21 3 2 25 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4335 ordered_query2835
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )) scalar065_10)

theorem coefficient_1240_1986 :
    rowColumnCheck integerGrams directData pair1240 1986 = true :=
  row_decoded_column integerGrams directData pair1240 pair1986 1986 pair_query1986.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1240 pair1986 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1240 pair1986 21 64 43 51 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1240.permutations
    pair_query1986.permutations (row_hnum_of_cached_queries integerGrams directData pair1240 pair1986 1240 1986 84 2 5 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1240
    pair_query1986 holo_map084 holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 43 51 64 7 3 3 14 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1450 ordered_query3481 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    51 43 64 83 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1458 ordered_query2945 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 43 51 21 83 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4331 ordered_query3438 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64
    51 43 21 7 3 17 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4339 ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0316 (by decide +kernel) )) scalar063_02)

theorem coefficient_1241_0566 :
    rowColumnCheck integerGrams directData pair1241 566 = true :=
  row_decoded_column integerGrams directData pair1241 pair0566 566 pair_query0566.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair0566 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1241 pair0566 21 65 8 66 0 0 0 0 0 pair_query1241.permutations pair_query0566.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1241 pair0566 1241 566 116 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1241 pair_query0566 holo_map116 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 66 65 2 1 15 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0639 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 66 8 65 118 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1473 ordered_query0601 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 8 66 21 118 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4363 ordered_query4443
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 8 21 2 1 29 5 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4421 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1165 (by decide +kernel) )) scalar065_10)

theorem coefficient_1241_1241 :
    rowColumnCheck integerGrams directData pair1241 1241 = true :=
  row_decoded_column integerGrams directData pair1241 pair1241 1241 pair_query1241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair1241 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1241
    pair1241 21 65 21 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1241.permutations pair_query1241.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1241 pair1241 1241 1241 116 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1241 pair_query1241 holo_map116
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 65 65 0 0 21 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 65
    21 65 116 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1472 ordered_query1472 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 21 65 21 116 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4376 ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 65 21 21 0 0 65 21 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4376 (by decide +kernel) )) scalar056_13)

theorem coefficient_1241_1534 :
    rowColumnCheck integerGrams directData pair1241 1534 = true :=
  row_decoded_column integerGrams directData pair1241 pair1534 1534 pair_query1534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair1534 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1241
    pair1534 21 65 28 64 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1241.permutations pair_query1534.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1241 pair1534 1241 1534 116 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1241 pair_query1534
    holo_map116 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28 64 65 32 1 35 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1435 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1439 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 64 28 65 84 2 5 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1471 ordered_query1941 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 64 21 84 2 15 14 28 1 1 9364787608797905409387662400
    9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4383 ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0434 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 64 28 21 32 1 29 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4419 ordered_query1897
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1185 (by decide +kernel) )) scalar036_01)

theorem coefficient_1241_1607 :
    rowColumnCheck integerGrams directData pair1241 1607 = true :=
  row_decoded_column integerGrams directData pair1241 pair1607 1607 pair_query1607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair1607 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1241 pair1607 21 65 30 62 0 0 0 0 0 pair_query1241.permutations pair_query1607.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1241 pair1607 1241 1607 116 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1241 pair_query1607 holo_map116 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    30 62 65 102 2 21 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query4219 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 62 30 65 18 2 6 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1469 ordered_query2075 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 30 62 21 18 2 18 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4385 ordered_query4175
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 62 30 21 102 2 16 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4417 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) )) scalar065_10)

theorem coefficient_1241_1746 :
    rowColumnCheck integerGrams directData pair1241 1746 = true :=
  row_decoded_column integerGrams directData pair1241 pair1746 1746 pair_query1746.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair1746 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1241 pair1746 21 65 34 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1241.permutations
    pair_query1746.permutations (row_hnum_of_cached_queries integerGrams directData pair1241 pair1746 1241 1746 116 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1241
    pair_query1746 holo_map116 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 34 63 65 98 2 22 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1441 ordered_query4286 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    63 34 65 22 3 3 6 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1470 ordered_query2343 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 34 63 21 22 3 12 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4389 ordered_query4242 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 63 34 21 98 2 16 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4418 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0475 (by decide +kernel) )) scalar056_02)

theorem coefficient_1241_1772 :
    rowColumnCheck integerGrams directData pair1241 1772 = true :=
  row_decoded_column integerGrams directData pair1241 pair1772 1772 pair_query1772.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair1772 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1241 pair1772 21 65 35 57 0 0 0 0 0 pair_query1241.permutations pair_query1772.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1241 pair1772 1241 1772 116 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1241 pair_query1772 holo_map116 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    35 57 65 34 1 25 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1009 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 57 35 65 86 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1464 ordered_query2410 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 35 57 21 86 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4390 ordered_query3840
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57 35 21 34 1 19 35 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4412 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0795 (by decide +kernel) )) scalar065_10)

theorem coefficient_1241_1807 :
    rowColumnCheck integerGrams directData pair1241 1807 = true :=
  row_decoded_column integerGrams directData pair1241 pair1807 1807 pair_query1807.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair1807 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1241
    pair1807 21 65 36 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1241.permutations pair_query1807.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1241 pair1807 1241 1807 116 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1241 pair_query1807
    holo_map116 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36 61 65 38 2 22 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1443 ordered_query4152 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0623 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    61 36 65 82 3 3 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1468 ordered_query2477 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 36 61 21 82 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4391 ordered_query4108 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 61 36 21 38 2 16 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4416 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0475 (by decide +kernel) )) scalar056_06)

theorem coefficient_1241_1967 :
    rowColumnCheck integerGrams directData pair1241 1967 = true :=
  row_decoded_column integerGrams directData pair1241 pair1967 1967 pair_query1967.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair1967 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1241
    pair1967 21 65 42 56 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1241.permutations pair_query1967.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1241 pair1967 1241 1967 116 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1241 pair_query1967
    holo_map116 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 42 56 65 3 2 6 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1449 ordered_query3817 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 56
    42 65 119 3 5 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1463 ordered_query2879 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 42 56 21 119 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4397
    ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 56 42 21 3 2 26 15 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4411 ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0743 (by decide +kernel) )) scalar056_06)

theorem coefficient_1241_2053 :
    rowColumnCheck integerGrams directData pair1241 2053 = true :=
  row_decoded_column integerGrams directData pair1241 pair2053 2053 pair_query2053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1241 pair2053 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1241 pair2053 21 65 46 52 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1241.permutations
    pair_query2053.permutations (row_hnum_of_cached_queries integerGrams directData pair1241 pair2053 1241 2053 116 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1241
    pair_query2053 holo_map116 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 46 52 65 103 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1453 ordered_query3549 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    52 46 65 19 2 6 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1459 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 46 52 21 19 2 26 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query4401 ordered_query3505 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 52 46 21 103 3 17 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4407 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) )) scalar056_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
