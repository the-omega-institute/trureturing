/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch007.coefficient_0294_1248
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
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

theorem coefficient_0294_1248 :
    rowColumnCheck integerGrams directData pair0294 1248 = true :=
  row_decoded_column integerGrams directData pair0294 pair1248 1248 pair_query1248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair1248 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair1248 4 36 22 27 0 0 0 0 0 pair_query0294.permutations pair_query1248.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair1248 294 1248 100 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query1248 holo_map100 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    22 27 36 70 2 8 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 27 22 36 34 1 4 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1510 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 27 4 34 1 36 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2434 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 27 22 4 70 2 27 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2439 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_1957 :
    rowColumnCheck integerGrams directData pair0294 1957 = true :=
  row_decoded_column integerGrams directData pair0294 pair1957 1957 pair_query1957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair1957 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair1957 4 36 42 46 0 0 0 0 0 pair_query0294.permutations pair_query1957.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair1957 294 1957 100 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query1957 holo_map100 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    42 46 36 65 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query3118 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 46 42 36 37 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query2850 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 42 46 4 37 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2454 ordered_query3086
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 46 42 4 65 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2458 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_2162 :
    rowColumnCheck integerGrams directData pair0294 2162 = true :=
  row_decoded_column integerGrams directData pair0294 pair2162 2162 pair_query2162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair2162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair2162 4 36 52 56 0 0 0 0 0 pair_query0294.permutations pair_query2162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair2162 294 2162 100 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query2162 holo_map100 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    52 56 36 81 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query3788 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 52 36 53 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query3520 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 52 56 4 53 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2464 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 56 52 4 81 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2468 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0294_2267 :
    rowColumnCheck integerGrams directData pair0294 2267 = true :=
  row_decoded_column integerGrams directData pair0294 pair2267 2267 pair_query2267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair2267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0294 pair2267 4 36 62 66 0 0 0 0 0 pair_query0294.permutations pair_query2267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0294 pair2267 294 2267 100 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0294 pair_query2267 holo_map100 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    62 66 36 80 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query4458 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 62 36 52 3 0 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query4190 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 62 66 4 52 3 4 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2474 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 66 62 4 80 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2478 ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0295_0041 :
    rowColumnCheck integerGrams directData pair0295 41 = true :=
  row_decoded_column integerGrams directData pair0295 pair0041 41 pair_query0041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0041 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0295 pair0041 4 37 0 41 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0295.permutations
    pair_query0041.permutations (row_hnum_of_cached_queries integerGrams directData pair0295 pair0041 295 41 5 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0295
    pair_query0041 holo_map005 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 41 37 4 1 10 17 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 0 37 1 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0309 ordered_query0037 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 41 4 1 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 41 0 4 4 1 7 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2520 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0280 (by decide +kernel) )) scalar030_05)

theorem coefficient_0295_0295 :
    rowColumnCheck integerGrams directData pair0295 295 = true :=
  row_decoded_column integerGrams directData pair0295 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0295 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0295
    pair0295 4 37 4 37 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0295.permutations pair_query0295.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0295 pair0295 295 295 5 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0295 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 37 37 0 0 4 37 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0272
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 4 37 5 2 1 1 28 1 1
    66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0305 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 4 37 4 5 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2483 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 4 4 0 0 37 4 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2516 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2483 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0295_0358 :
    rowColumnCheck integerGrams directData pair0295 358 = true :=
  row_decoded_column integerGrams directData pair0295 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0358 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0295 pair0358 4 37 5 38 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0295.permutations
    pair_query0358.permutations (row_hnum_of_cached_queries integerGrams directData pair0295 pair0358 295 358 5 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0295
    pair_query0358 holo_map005 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 38 37 8 1 1 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0273 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    38 5 37 13 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0306 ordered_query0372 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 5 38 4 13 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2484
    ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 5 4 8 1 7 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0291
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0295_0420 :
    rowColumnCheck integerGrams directData pair0295 420 = true :=
  row_decoded_column integerGrams directData pair0295 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0420 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0295 pair0420 4 37 6 39 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0295.permutations
    pair_query0420.permutations (row_hnum_of_cached_queries integerGrams directData pair0295 pair0420 295 420 5 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0295
    pair_query0420 holo_map005 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 39 37 136 1 1 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0274 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    39 6 37 141 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0307 ordered_query0439 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 6 39 4 141 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2485
    ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 6 4 136 1 7 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0291
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0295_0481 :
    rowColumnCheck integerGrams directData pair0295 481 = true :=
  row_decoded_column integerGrams directData pair0295 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0481 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0295 pair0481 4 37 7 40 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0295.permutations
    pair_query0481.permutations (row_hnum_of_cached_queries integerGrams directData pair0295 pair0481 295 481 5 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0295
    pair_query0481 holo_map005 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 40 37 128 1 1 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0275 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    40 7 37 133 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0308 ordered_query0506 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 7 40 4 133 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2486
    ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 7 4 128 1 7 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0291
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0295_0543 :
    rowColumnCheck integerGrams directData pair0295 543 = true :=
  row_decoded_column integerGrams directData pair0295 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0543 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0295 pair0543 4 37 8 43 0 0 0 0 0 pair_query0295.permutations pair_query0543.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0295 pair0543 295 543 5 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0543 holo_map005 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 43
    37 64 1 30 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1217 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 8 37 69 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 8 43 4 69 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2487 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 8 4 64 1 7 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0300 (by decide +kernel) )) scalar065_10)

theorem coefficient_0295_0768 :
    rowColumnCheck integerGrams directData pair0295 768 = true :=
  row_decoded_column integerGrams directData pair0295 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0768 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0295 pair0768 4 37 12 42 0 0 0 0 0 pair_query0295.permutations pair_query0768.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0295 pair0768 295 768 5 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0768 holo_map005 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 42
    37 68 1 20 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0817 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 12 37 65 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 12 42 4 65 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2491 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 12 4 68 1 7 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0310 (by decide +kernel) )) scalar065_10)

theorem coefficient_0295_1174 :
    rowColumnCheck integerGrams directData pair0295 1174 = true :=
  row_decoded_column integerGrams directData pair0295 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1174 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0295 pair1174 4 37 20 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0295.permutations
    pair_query1174.permutations (row_hnum_of_cached_queries integerGrams directData pair0295 pair1174 295 1174 5 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0295
    pair_query1174 holo_map005 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 44 37 2 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0288 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 44 20 37 7 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0312 ordered_query1377 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 20 44 4 7 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2499 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    44 20 4 2 1 7 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2523 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0294 (by decide +kernel) )) scalar063_03)

theorem coefficient_0295_1476 :
    rowColumnCheck integerGrams directData pair0295 1476 = true :=
  row_decoded_column integerGrams directData pair0295 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1476 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0295 pair1476 4 37 27 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0295.permutations
    pair_query1476.permutations (row_hnum_of_cached_queries integerGrams directData pair0295 pair1476 295 1476 5 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0295
    pair_query1476 holo_map005 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 45 37 34 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0295 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 45 27 37 39 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0313 ordered_query1846 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 27 45 4 39 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2506 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    45 27 4 34 1 7 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2524 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0294 (by decide +kernel) )) scalar063_03)

theorem coefficient_0295_1729 :
    rowColumnCheck integerGrams directData pair0295 1729 = true :=
  row_decoded_column integerGrams directData pair0295 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1729 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0295 pair1729 4 37 34 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0295.permutations
    pair_query1729.permutations (row_hnum_of_cached_queries integerGrams directData pair0295 pair1729 295 1729 5 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0295
    pair_query1729 holo_map005 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 46 37 32 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0302 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 46 34 37 37 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0314 ordered_query2315 First066Data.first066_mixed_map037
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 34 46 4 37 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2513 ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 46 34 4 32 1 7 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2525 ordered_query2282 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0294 (by decide +kernel) )) scalar063_03)

theorem coefficient_0295_2082 :
    rowColumnCheck integerGrams directData pair0295 2082 = true :=
  row_decoded_column integerGrams directData pair0295 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2082 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0295 pair2082 4 37 47 61 0 0 0 0 0 pair_query0295.permutations pair_query2082.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0295 pair2082 295 2082 5 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2082 holo_map005 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47
    61 37 21 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0315 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 47 37 16 1 4 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 61 4 16 1 30 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2526 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 61 47 4 21 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2540 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0295_2148 :
    rowColumnCheck integerGrams directData pair0295 2148 = true :=
  row_decoded_column integerGrams directData pair0295 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0295 pair2148 4 37 51 57 0 0 0 0 0 pair_query0295.permutations pair_query2148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0295 pair2148 295 2148 5 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2148 holo_map005 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51
    57 37 17 1 4 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 57 51 37 20 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0325 ordered_query3454 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 51 57 4 20 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2530 ordered_query3823
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 51 4 17 1 20 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2536 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) )) scalar065_10)

theorem coefficient_0295_2169 :
    rowColumnCheck integerGrams directData pair0295 2169 = true :=
  row_decoded_column integerGrams directData pair0295 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2169 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0295 pair2169 4 37 52 63 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0295.permutations
    pair_query2169.permutations (row_hnum_of_cached_queries integerGrams directData pair0295 pair2169 295 2169 5 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0295
    pair_query2169 holo_map005 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 52 63 37 81 2 9 25 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0320 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 52 37 84 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0331 ordered_query3521
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 52 63 4 84 2 24 19 28 (-1) (-1)
    (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2531 ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 63 52 4 81 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2542
    ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0295_2182 :
    rowColumnCheck integerGrams directData pair0295 2182 = true :=
  row_decoded_column integerGrams directData pair0295 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2182 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0295
    pair2182 4 37 53 62 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0295.permutations pair_query2182.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0295 pair2182 295 2182 5 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2182 holo_map005
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 53 62 37 85 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0321 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 62 53 37 80 2 9 21 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0330 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 53 62 4 80 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2532
    ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 62 53 4 85 2 20 19 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2541 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0296_0107 :
    rowColumnCheck integerGrams directData pair0296 107 = true :=
  row_decoded_column integerGrams directData pair0296 pair0107 107 pair_query0107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0107 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0296
    pair0107 4 38 1 41 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0296.permutations pair_query0107.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0296 pair0107 296 107 13 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0107 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 41 38 12 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 1 38 1 1 4 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0309 ordered_query0105 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 1 41 4 1 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2547
    ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 1 4 12 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0296_0296 :
    rowColumnCheck integerGrams directData pair0296 296 = true :=
  row_decoded_column integerGrams directData pair0296 pair0296 296 pair_query0296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0296 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0296 pair0296 4 38 4 38 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0296.permutations
    pair_query0296.permutations (row_hnum_of_cached_queries integerGrams directData pair0296 pair0296 296 296 13 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0296
    pair_query0296 holo_map013 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 38 38 0 0 4 38 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0306 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 38 4 38 13 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0306 ordered_query0306 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 4 38 4 13 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2550 ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    38 4 4 0 0 38 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2584 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2550 (by decide +kernel) )) scalar030_06)

theorem coefficient_0296_0357 :
    rowColumnCheck integerGrams directData pair0296 357 = true :=
  row_decoded_column integerGrams directData pair0296 pair0357 357 pair_query0357.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0357 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0296
    pair0357 4 38 5 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0296.permutations pair_query0357.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0296 pair0357 296 357 13 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0357 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 37 38 8 1 1 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0273
    ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 5 38 5 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0305 ordered_query0373 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 38 5 37 4 5 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2551 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 5 4 8 1 17 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2583 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0691 (by decide +kernel) )) scalar030_03)

theorem coefficient_0296_0421 :
    rowColumnCheck integerGrams directData pair0296 421 = true :=
  row_decoded_column integerGrams directData pair0296 pair0421 421 pair_query0421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0296 pair0421 4 38 6 40 0 0 0 0 0 pair_query0296.permutations pair_query0421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0296 pair0421 296 421 13 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0421 holo_map013 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 40
    38 136 1 1 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 40 6 38 133 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query0440 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 6 40 4 133 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2552 ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 6 4 136 1 27 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1091 (by decide +kernel) )) scalar065_10)

theorem coefficient_0296_0480 :
    rowColumnCheck integerGrams directData pair0296 480 = true :=
  row_decoded_column integerGrams directData pair0296 pair0480 480 pair_query0480.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0480 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0296 pair0480 4 38 7 39 0 0 0 0 0 pair_query0296.permutations pair_query0480.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0296 pair0480 296 480 13 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0480 holo_map013 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 39
    38 128 1 1 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 39 7 38 141 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query0507 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 7 39 4 141 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2553 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 7 4 128 1 37 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2585 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1491 (by decide +kernel) )) scalar065_10)

theorem coefficient_0296_0601 :
    rowColumnCheck integerGrams directData pair0296 601 = true :=
  row_decoded_column integerGrams directData pair0296 pair0601 601 pair_query0601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0601 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0296 pair0601 4 38 9 43 0 0 0 0 0 pair_query0296.permutations pair_query0601.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0296 pair0601 296 601 13 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0601 holo_map013 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9 43
    38 72 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 9 38 69 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query0641 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 9 43 4 69 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2555 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 9 4 72 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0296_0822 :
    rowColumnCheck integerGrams directData pair0296 822 = true :=
  row_decoded_column integerGrams directData pair0296 pair0822 822 pair_query0822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0296 pair0822 4 38 13 42 0 0 0 0 0 pair_query0296.permutations pair_query0822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0296 pair0822 296 822 13 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0822 holo_map013 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13 42
    38 76 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 13 38 65 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query0909 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 13 42 4 65 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2559 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 13 4 76 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0296_2101 :
    rowColumnCheck integerGrams directData pair0296 2101 = true :=
  row_decoded_column integerGrams directData pair0296 pair2101 2101 pair_query2101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair2101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0296 pair2101 4 38 48 61 0 0 0 0 0 pair_query0296.permutations pair_query2101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0296 pair2101 296 2101 13 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0296 pair_query2101 holo_map013 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 48 61
    38 29 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query4125 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 61 48 38 16 1 4 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3254 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 48 61 4 16 1 31 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2594 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 61 48 4 29 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query2607 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0296_2149 :
    rowColumnCheck integerGrams directData pair0296 2149 = true :=
  row_decoded_column integerGrams directData pair0296 pair2149 2149 pair_query2149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair2149 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0296 pair2149 4 38 51 58 0 0 0 0 0 pair_query0296.permutations pair_query2149.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0296 pair2149 296 2149 13 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0296 pair_query2149 holo_map013 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 58
    38 17 1 4 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query3924 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 58 51 38 28 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query3455 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 51 58 4 28 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2597 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 58 51 4 17 1 21 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2604 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) )) scalar065_10)

theorem coefficient_0297_0172 :
    rowColumnCheck integerGrams directData pair0297 172 = true :=
  row_decoded_column integerGrams directData pair0297 pair0172 172 pair_query0172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0172 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0297
    pair0172 4 39 2 41 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0297.permutations pair_query0172.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0297 pair0172 297 172 141 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0172 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 41 39 140 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 2 39 1 1 4 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0309 ordered_query0173 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 2 41 4 1 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2615
    ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 2 4 140 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0297_0297 :
    rowColumnCheck integerGrams directData pair0297 297 = true :=
  row_decoded_column integerGrams directData pair0297 pair0297 297 pair_query0297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0297 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0297 pair0297 4 39 4 39 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0297.permutations
    pair_query0297.permutations (row_hnum_of_cached_queries integerGrams directData pair0297 pair0297 297 297 141 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0297
    pair_query0297 holo_map141 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 39 39 0 0 4 39 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0307 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 39 4 39 141 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0307 ordered_query0307 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 4 39 4 141 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2617 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    39 4 4 0 0 39 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2652 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2617 (by decide +kernel) )) scalar030_06)

theorem coefficient_0297_0360 :
    rowColumnCheck integerGrams directData pair0297 360 = true :=
  row_decoded_column integerGrams directData pair0297 pair0360 360 pair_query0360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0360 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0297 pair0360 4 39 5 40 0 0 0 0 0 pair_query0297.permutations pair_query0360.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0297 pair0360 297 360 141 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0360 holo_map141 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    40 39 8 1 1 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 40 5 39 133 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query0374 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 5 40 4 133 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2618 ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 5 4 8 1 27 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2653 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1091 (by decide +kernel) )) scalar065_10)

theorem coefficient_0297_0418 :
    rowColumnCheck integerGrams directData pair0297 418 = true :=
  row_decoded_column integerGrams directData pair0297 pair0418 418 pair_query0418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0418 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0297
    pair0418 4 39 6 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0297.permutations pair_query0418.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0297 pair0418 297 418 141 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0418 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 37 39 136 1 1 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0274 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 6 39 5 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0305 ordered_query0441 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 39 6 37 4 5 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2619 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 6 4 136 1 17 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2650 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0691 (by decide +kernel) )) scalar030_03)

theorem coefficient_0297_0479 :
    rowColumnCheck integerGrams directData pair0297 479 = true :=
  row_decoded_column integerGrams directData pair0297 pair0479 479 pair_query0479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0479 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0297 pair0479 4 39 7 38 0 0 0 0 0 pair_query0297.permutations pair_query0479.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0297 pair0479 297 479 141 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0479 holo_map141 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7
    38 39 128 1 1 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 38 7 39 13 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query0508 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 7 38 4 13 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2620 ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 7 4 128 1 27 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2651 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1091 (by decide +kernel) )) scalar065_10)

theorem coefficient_0297_0658 :
    rowColumnCheck integerGrams directData pair0297 658 = true :=
  row_decoded_column integerGrams directData pair0297 pair0658 658 pair_query0658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0658 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0297 pair0658 4 39 10 43 0 0 0 0 0 pair_query0297.permutations pair_query0658.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0297 pair0658 297 658 141 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0658 holo_map141 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 43
    39 200 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 10 39 69 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query0709 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 10 43 4 69 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2623 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 10 4 200 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0674 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0297_0875 :
    rowColumnCheck integerGrams directData pair0297 875 = true :=
  row_decoded_column integerGrams directData pair0297 pair0875 875 pair_query0875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0875 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0297 pair0875 4 39 14 42 0 0 0 0 0 pair_query0297.permutations pair_query0875.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0297 pair0875 297 875 141 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0875 holo_map141 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 42
    39 204 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 14 39 65 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query0977 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 14 42 4 65 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2627 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 14 4 204 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0942 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0297_2119 :
    rowColumnCheck integerGrams directData pair0297 2119 = true :=
  row_decoded_column integerGrams directData pair0297 pair2119 2119 pair_query2119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair2119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0297 pair2119 4 39 49 61 0 0 0 0 0 pair_query0297.permutations pair_query2119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0297 pair2119 297 2119 141 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0297 pair_query2119 holo_map141 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 49
    61 39 157 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query4126 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 49 39 16 1 4 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3322 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 49 61 4 16 1 32 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2662 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 61 49 4 157 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2674 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0297_2150 :
    rowColumnCheck integerGrams directData pair0297 2150 = true :=
  row_decoded_column integerGrams directData pair0297 pair2150 2150 pair_query2150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair2150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0297 pair2150 4 39 51 59 0 0 0 0 0 pair_query0297.permutations pair_query2150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0297 pair2150 297 2150 141 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0297 pair_query2150 holo_map141 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51
    59 39 17 1 4 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query3992 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 59 51 39 156 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query3456 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 51 59 4 156 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2664 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 59 51 4 17 1 22 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2672 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )) scalar065_10)

theorem coefficient_0298_0236 :
    rowColumnCheck integerGrams directData pair0298 236 = true :=
  row_decoded_column integerGrams directData pair0298 pair0236 236 pair_query0236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0236 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0298
    pair0236 4 40 3 41 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0298.permutations pair_query0236.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0298 pair0236 298 236 133 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0236 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 41 40 132 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 3 40 1 1 4 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0309 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 41 4 1 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2683
    ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 3 4 132 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0298_0298 :
    rowColumnCheck integerGrams directData pair0298 298 = true :=
  row_decoded_column integerGrams directData pair0298 pair0298 298 pair_query0298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0298 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0298 pair0298 4 40 4 40 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0298.permutations
    pair_query0298.permutations (row_hnum_of_cached_queries integerGrams directData pair0298 pair0298 298 298 133 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0298
    pair_query0298 holo_map133 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 40 40 0 0 4 40 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0308 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 40 4 40 133 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0308 ordered_query0308 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 4 40 4 133 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2684 ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    40 4 4 0 0 40 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2720 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2684 (by decide +kernel) )) scalar030_06)

theorem coefficient_0298_0359 :
    rowColumnCheck integerGrams directData pair0298 359 = true :=
  row_decoded_column integerGrams directData pair0298 pair0359 359 pair_query0359.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0359 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0298 pair0359 4 40 5 39 0 0 0 0 0 pair_query0298.permutations pair_query0359.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0298 pair0359 298 359 133 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0359 holo_map133 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    39 40 8 1 1 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 39 5 40 141 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query0375 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 5 39 4 141 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2685 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 5 4 8 1 37 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2719 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1491 (by decide +kernel) )) scalar065_10)

theorem coefficient_0298_0419 :
    rowColumnCheck integerGrams directData pair0298 419 = true :=
  row_decoded_column integerGrams directData pair0298 pair0419 419 pair_query0419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0419 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0298 pair0419 4 40 6 38 0 0 0 0 0 pair_query0298.permutations pair_query0419.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0298 pair0419 298 419 133 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0419 holo_map133 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6
    38 40 136 1 1 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 38 6 40 13 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query0442 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 6 38 4 13 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2686 ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 6 4 136 1 37 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2718 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1491 (by decide +kernel) )) scalar065_10)

theorem coefficient_0298_0478 :
    rowColumnCheck integerGrams directData pair0298 478 = true :=
  row_decoded_column integerGrams directData pair0298 pair0478 478 pair_query0478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0478 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0298
    pair0478 4 40 7 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0298.permutations pair_query0478.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0298 pair0478 298 478 133 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0478 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 37 40 128 1 1 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0275 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 7 40 5 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0305 ordered_query0509 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 7 37 4 5 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2687 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 7 4 128 1 17 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2717 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0691 (by decide +kernel) )) scalar030_03)

theorem coefficient_0298_0714 :
    rowColumnCheck integerGrams directData pair0298 714 = true :=
  row_decoded_column integerGrams directData pair0298 pair0714 714 pair_query0714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0714 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0298 pair0714 4 40 11 43 0 0 0 0 0 pair_query0298.permutations pair_query0714.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0298 pair0714 298 714 133 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0714 holo_map133 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 43
    40 192 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 11 40 69 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 43 4 69 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2691 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 11 4 192 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0741 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0298_0927 :
    rowColumnCheck integerGrams directData pair0298 927 = true :=
  row_decoded_column integerGrams directData pair0298 pair0927 927 pair_query0927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0927 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0298 pair0927 4 40 15 42 0 0 0 0 0 pair_query0298.permutations pair_query0927.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0298 pair0927 298 927 133 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0927 holo_map133 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15 42
    40 196 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 15 40 65 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 15 42 4 65 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2695 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 15 4 196 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2722 ordered_query1009 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0298_2136 :
    rowColumnCheck integerGrams directData pair0298 2136 = true :=
  row_decoded_column integerGrams directData pair0298 pair2136 2136 pair_query2136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair2136 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0298 pair2136 4 40 50 61 0 0 0 0 0 pair_query0298.permutations pair_query2136.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0298 pair2136 298 2136 133 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0298 pair_query2136 holo_map133 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 50
    61 40 149 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query4127 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 50 40 16 1 4 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 61 4 16 1 33 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2730 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 61 50 4 149 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2741 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0298_2151 :
    rowColumnCheck integerGrams directData pair0298 2151 = true :=
  row_decoded_column integerGrams directData pair0298 pair2151 2151 pair_query2151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair2151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0298 pair2151 4 40 51 60 0 0 0 0 0 pair_query0298.permutations pair_query2151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0298 pair2151 298 2151 133 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0298 pair_query2151 holo_map133 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51
    60 40 17 1 4 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 60 51 40 148 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query3457 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 51 60 4 148 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2731 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 51 4 17 1 23 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2740 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_0037 :
    rowColumnCheck integerGrams directData pair0299 37 = true :=
  row_decoded_column integerGrams directData pair0299 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0037 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0299 pair0037 4 41 0 37 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0299.permutations
    pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData pair0299 pair0037 299 37 1 1 4 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0299
    pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 37 41 4 1 10 7 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    37 0 41 5 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0305 ordered_query0041 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 0 37 4 5 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2747
    ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 0 4 4 1 17 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2784 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0680
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0299_0104 :
    rowColumnCheck integerGrams directData pair0299 104 = true :=
  row_decoded_column integerGrams directData pair0299 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0104 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299
    pair0104 4 41 1 38 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0299.permutations pair_query0104.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0299 pair0104 299 104 1 1 4 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0104 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 38 41 12 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 38 1 41 13 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0306 ordered_query0108 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 1 38 4 13 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2748 ordered_query2550 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 1 4 12 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0299_0170 :
    rowColumnCheck integerGrams directData pair0299 170 = true :=
  row_decoded_column integerGrams directData pair0299 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0170 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299
    pair0170 4 41 2 39 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0299.permutations pair_query0170.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0299 pair0170 299 170 1 1 4 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0170 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 39 41 140 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 39 2 41 141 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0307 ordered_query0175 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 2 39 4 141 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2749 ordered_query2617 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 2 4 140 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0299_0235 :
    rowColumnCheck integerGrams directData pair0299 235 = true :=
  row_decoded_column integerGrams directData pair0299 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0235 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299
    pair0235 4 41 3 40 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0299.permutations pair_query0235.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0299 pair0235 299 235 1 1 4 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0235 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 40 41 132 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 40 3 41 133 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0308 ordered_query0242 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 3 40 4 133 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2750 ordered_query2684 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 3 4 132 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0299_0299 :
    rowColumnCheck integerGrams directData pair0299 299 = true :=
  row_decoded_column integerGrams directData pair0299 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0299 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0299 pair0299 4 41 4 41 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0299.permutations
    pair_query0299.permutations (row_hnum_of_cached_queries integerGrams directData pair0299 pair0299 299 299 1 1 4 4 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0299
    pair_query0299 holo_map001 holo_dim1 holo_nums1 entry_holo1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 41 41 0 0 4 41 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0309 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 41 4 41 1 1 4 4 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0309 ordered_query0309 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4 41 4 1 1 14 14 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2751 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 41 4 4 0 0 41 4 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2788 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2751 (by decide +kernel) )) scalar057_06)

theorem coefficient_0299_0542 :
    rowColumnCheck integerGrams directData pair0299 542 = true :=
  row_decoded_column integerGrams directData pair0299 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0542 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0299 pair0542 4 41 8 42 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0299.permutations
    pair_query0542.permutations (row_hnum_of_cached_queries integerGrams directData pair0299 pair0542 299 542 1 1 4 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0299
    pair_query0542 holo_map001 holo_dim1 holo_nums1 entry_holo1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 42 41 64 1 30 27 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0276 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 8 41 65 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0310 ordered_query0577 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 8 42 4 65 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2755 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 42 8 4 64 1 37 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2789 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1500 (by decide +kernel) )) scalar057_01)

theorem coefficient_0299_0769 :
    rowColumnCheck integerGrams directData pair0299 769 = true :=
  row_decoded_column integerGrams directData pair0299 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0769 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0299 pair0769 4 41 12 43 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0299.permutations
    pair_query0769.permutations (row_hnum_of_cached_queries integerGrams directData pair0299 pair0769 299 769 1 1 4 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0299
    pair_query0769 holo_map001 holo_dim1 holo_nums1 entry_holo1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 43 41 68 1 20 37 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0280 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0837 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 12 41 69 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0311 ordered_query0845 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 43 4 69 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2759 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 43 12 4 68 1 27 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2790 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1110 (by decide +kernel) )) scalar057_01)

theorem coefficient_0299_0980 :
    rowColumnCheck integerGrams directData pair0299 980 = true :=
  row_decoded_column integerGrams directData pair0299 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0980 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299
    pair0980 4 41 16 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0299.permutations pair_query0980.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0299 pair0980 299 980 1 1 4 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0980 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 44 41 6 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 44 16 41 7 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0312 ordered_query1113 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 16 44 4 7 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2763 ordered_query2952 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 16 4 6 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2791 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0299_1310 :
    rowColumnCheck integerGrams directData pair0299 1310 = true :=
  row_decoded_column integerGrams directData pair0299 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair1310 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299
    pair1310 4 41 23 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0299.permutations pair_query1310.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0299 pair1310 299 1310 1 1 4 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0299 pair_query1310 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 45 41 38 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 45 23 41 39 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0313 ordered_query1582 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 23 45 4 39 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2770 ordered_query3019 mixed_map039
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 23 4 38 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2792 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0299_1591 :
    rowColumnCheck integerGrams directData pair0299 1591 = true :=
  row_decoded_column integerGrams directData pair0299 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair1591 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299
    pair1591 4 41 30 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0299.permutations pair_query1591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0299 pair1591 299 1591 1 1 4 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0299 pair_query1591 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 46 41 36 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0298 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 46
    30 41 37 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0314 ordered_query2051 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 30 46 4 37 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2777 ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 46
    30 4 36 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2793 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0299_2078 :
    rowColumnCheck integerGrams directData pair0299 2078 = true :=
  row_decoded_column integerGrams directData pair0299 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2078 4 41 47 57 0 0 0 0 0 pair_query0299.permutations pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2078 299 2078 1 1 4 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47
    57 41 21 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0315 ordered_query3860 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 57 47 41 20 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0325 ordered_query3190 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 47 57 4 20 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2794 ordered_query3823
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 57 47 4 21 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2804 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2098 :
    rowColumnCheck integerGrams directData pair0299 2098 = true :=
  row_decoded_column integerGrams directData pair0299 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2098 4 41 48 58 0 0 0 0 0 pair_query0299.permutations pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2098 299 2098 1 1 4 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 48
    58 41 29 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query3927 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 58 48 41 28 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query3257 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 48 58 4 28 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2795 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 58 48 4 29 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2805 ordered_query3220 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2117 :
    rowColumnCheck integerGrams directData pair0299 2117 = true :=
  row_decoded_column integerGrams directData pair0299 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2117 4 41 49 59 0 0 0 0 0 pair_query0299.permutations pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2117 299 2117 1 1 4 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 49
    59 41 157 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query3994 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 59 49 41 156 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query3324 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 49 59 4 156 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2796 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 59 49 4 157 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2806 ordered_query3287 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2135 :
    rowColumnCheck integerGrams directData pair0299 2135 = true :=
  row_decoded_column integerGrams directData pair0299 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2135 4 41 50 60 0 0 0 0 0 pair_query0299.permutations pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2135 299 2135 1 1 4 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 50
    60 41 149 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query4061 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 60 50 41 148 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query3391 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 50 60 4 148 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2797 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 60 50 4 149 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2807 ordered_query3354 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2152 :
    rowColumnCheck integerGrams directData pair0299 2152 = true :=
  row_decoded_column integerGrams directData pair0299 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2152 4 41 51 61 0 0 0 0 0 pair_query0299.permutations pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2152 299 2152 1 1 4 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51
    61 41 17 1 4 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 51 41 16 1 4 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3458 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 51 61 4 16 1 34 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61 51 4 17 1 24 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2808 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0974 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2168 :
    rowColumnCheck integerGrams directData pair0299 2168 = true :=
  row_decoded_column integerGrams directData pair0299 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2168 4 41 52 62 0 0 0 0 0 pair_query0299.permutations pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2168 299 2168 1 1 4 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 52
    62 41 81 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query4195 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 52 41 80 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query3525 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 52 62 4 80 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2799 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 62 52 4 81 2 23 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2809 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2183 :
    rowColumnCheck integerGrams directData pair0299 2183 = true :=
  row_decoded_column integerGrams directData pair0299 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2183 4 41 53 63 0 0 0 0 0 pair_query0299.permutations pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2183 299 2183 1 1 4 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 53
    63 41 85 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 53 41 84 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 63 4 84 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2800 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 63 53 4 85 2 22 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2810 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2197 :
    rowColumnCheck integerGrams directData pair0299 2197 = true :=
  row_decoded_column integerGrams directData pair0299 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2197 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2197 4 41 54 64 0 0 0 0 0 pair_query0299.permutations pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2197 299 2197 1 1 4 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 54
    64 41 23 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query4329 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 54 41 22 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query3659 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 54 64 4 22 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2801 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 64 54 4 23 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2811 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2210 :
    rowColumnCheck integerGrams directData pair0299 2210 = true :=
  row_decoded_column integerGrams directData pair0299 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2210 4 41 55 65 0 0 0 0 0 pair_query0299.permutations pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2210 299 2210 1 1 4 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 55
    65 41 55 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query4396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 55 41 54 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query3726 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 55 65 4 54 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2802 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 65 55 4 55 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2812 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0299_2222 :
    rowColumnCheck integerGrams directData pair0299 2222 = true :=
  row_decoded_column integerGrams directData pair0299 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0299 pair2222 4 41 56 66 0 0 0 0 0 pair_query0299.permutations pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0299 pair2222 299 2222 1 1 4 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 56
    66 41 53 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query4463 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 56 41 52 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query3793 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 56 66 4 52 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2803 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 66 56 4 53 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2813 ordered_query3756 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_0043 :
    rowColumnCheck integerGrams directData pair0300 43 = true :=
  row_decoded_column integerGrams directData pair0300 pair0043 43 pair_query0043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0043 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair0043 4 42 0 43 0 0 0 0 0 pair_query0300.permutations pair_query0043.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair0043 300 43 65 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0043 holo_map065 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    43 42 4 1 10 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0437 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 43 0 42 69 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query0042 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 0 43 4 69 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2814 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 0 4 4 1 27 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2857 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_0300 :
    rowColumnCheck integerGrams directData pair0300 300 = true :=
  row_decoded_column integerGrams directData pair0300 pair0300 300 pair_query0300.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0300 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0300 pair0300 4 42 4 42 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0300.permutations
    pair_query0300.permutations (row_hnum_of_cached_queries integerGrams directData pair0300 pair0300 300 300 65 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0300
    pair_query0300 holo_map065 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 42 42 0 0 4 42 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0310 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 42 4 42 65 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0310 ordered_query0310 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 4 42 4 65 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2818 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    42 4 4 0 0 42 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2856 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2818 (by decide +kernel) )) scalar047_03)

theorem coefficient_0300_0541 :
    rowColumnCheck integerGrams directData pair0300 541 = true :=
  row_decoded_column integerGrams directData pair0300 pair0541 541 pair_query0541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0541 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0300 pair0541 4 42 8 41 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0300.permutations
    pair_query0541.permutations (row_hnum_of_cached_queries integerGrams directData pair0300 pair0541 300 541 65 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0300 pair_query0541 holo_map065 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 41 42 64 1 30 37 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 41 8 42 1 1 4 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0309 ordered_query0578 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 8 41 4 1 1 15 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2822 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 41 8 4 64 1 27 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2855 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1100 (by decide +kernel) )) scalar030_02)

theorem coefficient_0300_0763 :
    rowColumnCheck integerGrams directData pair0300 763 = true :=
  row_decoded_column integerGrams directData pair0300 pair0763 763 pair_query0763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0763 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair0763 4 42 12 37 0 0 0 0 0 pair_query0300.permutations pair_query0763.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair0763 300 763 65 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0763 holo_map065 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12
    37 42 68 1 20 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0807 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 37 12 42 5 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0305 ordered_query0846 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 12 37 4 5 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2826 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 12 4 68 1 17 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2851 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_0818 :
    rowColumnCheck integerGrams directData pair0300 818 = true :=
  row_decoded_column integerGrams directData pair0300 pair0818 818 pair_query0818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0818 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair0818 4 42 13 38 0 0 0 0 0 pair_query0300.permutations pair_query0818.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair0818 300 818 65 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0818 holo_map065 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13
    38 42 76 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 38 13 42 13 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query0913 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 13 38 4 13 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2827 ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 13 4 76 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
