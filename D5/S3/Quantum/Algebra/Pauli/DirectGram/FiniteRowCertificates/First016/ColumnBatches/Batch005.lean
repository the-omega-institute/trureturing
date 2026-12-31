/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch005.coefficient_0971_1166
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0971_1166 :
    rowColumnCheck integerGrams directData pair0971 1166 = true :=
  row_decoded_column integerGrams directData pair0971 pair1166 1166 pair_query1166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0971 pair1166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0971 pair1166 16 35 20 36 0 0 0 0 0 pair_query0971.permutations pair_query1166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0971 pair1166 971 1166 102 2 10 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0971 pair_query1166 holo_map102 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    16 20 36 35 4 1 4 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0196 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 36 20 35 98 2 20 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1108 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 36 16 98 2 26 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2365 ordered_query2428 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 20 16 4 1 26 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query1356 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1054 (by decide +kernel) )) scalar065_10)

theorem coefficient_0971_1206 :
    rowColumnCheck integerGrams directData pair0971 1206 = true :=
  row_decoded_column integerGrams directData pair0971 pair1206 1206 pair_query1206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0971 pair1206 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0971 pair1206 16 35 21 30 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0971.permutations
    pair_query1206.permutations (row_hnum_of_cached_queries integerGrams directData pair0971 pair1206 971 1206 102 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0971 pair_query1206 holo_map102 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 30 35 68 1 4 6 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query1093 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0166 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 30 21 35 34 1 20 25 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1102 ordered_query1442
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0825 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 30 16 34 1 35 30 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2366 ordered_query2026 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 21 16 68 1 16 14 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2375
    ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0654 (by decide +kernel) )) scalar047_02)

theorem coefficient_0971_1255 :
    rowColumnCheck integerGrams directData pair0971 1255 = true :=
  row_decoded_column integerGrams directData pair0971 pair1255 1255 pair_query1255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0971 pair1255 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0971 pair1255 16 35 22 34 0 0 0 0 0 pair_query0971.permutations pair_query1255.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0971 pair1255 971 1255 102 2 10 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0971 pair_query1255 holo_map102 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    16 22 34 35 64 1 4 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0196 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 34 22 35 38 2 20 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1106 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 34 16 38 2 26 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2367 ordered_query2294 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 22 16 64 1 26 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query2379 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1054 (by decide +kernel) )) scalar065_10)

theorem coefficient_0971_1956 :
    rowColumnCheck integerGrams directData pair0971 1956 = true :=
  row_decoded_column integerGrams directData pair0971 pair1956 1956 pair_query1956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0971 pair1956 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0971 pair1956 16 35 42 45 0 0 0 0 0 pair_query0971.permutations pair_query1956.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0971 pair1956 971 1956 102 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0971 pair_query1956 holo_map102 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    16 42 45 35 71 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1114 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 45 42 35 33 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1117 ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 42 45 16 33 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2387 ordered_query3031
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45 42 16 71 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2390 ordered_query2830 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0971_2161 :
    rowColumnCheck integerGrams directData pair0971 2161 = true :=
  row_decoded_column integerGrams directData pair0971 pair2161 2161 pair_query2161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0971 pair2161 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0971 pair2161 16 35 52 55 0 0 0 0 0 pair_query0971.permutations pair_query2161.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0971 pair2161 971 2161 102 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0971 pair_query2161 holo_map102 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    16 52 55 35 87 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1124 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 55 52 35 49 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1127 ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52 55 16 49 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2397 ordered_query3701
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 55 52 16 87 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2400 ordered_query3500 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0971_2266 :
    rowColumnCheck integerGrams directData pair0971 2266 = true :=
  row_decoded_column integerGrams directData pair0971 pair2266 2266 pair_query2266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0971 pair2266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0971 pair2266 16 35 62 65 0 0 0 0 0 pair_query0971.permutations pair_query2266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0971 pair2266 971 2266 102 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0971 pair_query2266 holo_map102 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    16 62 65 35 86 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1134 ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 65 62 35 48 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1137 ordered_query4189 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 62 65 16 48 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2407 ordered_query4371
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 65 62 16 86 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2410 ordered_query4170 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_0029 :
    rowColumnCheck integerGrams directData pair0972 29 = true :=
  row_decoded_column integerGrams directData pair0972 pair0029 29 pair_query0029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair0029 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair0029 16 36 0 29 0 0 0 0 0 pair_query0972.permutations pair_query0029.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair0029 972 29 98 2 10 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query0029 holo_map098 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 0
    29 36 2 1 10 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1072 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0426 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 29 0 36 96 2 24 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1101 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 29 16 96 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2412 ordered_query1959
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 0 16 2 1 36 0 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2441 ordered_query0016 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_0286 :
    rowColumnCheck integerGrams directData pair0972 286 = true :=
  row_decoded_column integerGrams directData pair0972 pair0286 286 pair_query0286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair0286 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0972 pair0286 16 36 4 28 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0972.permutations
    pair_query0286.permutations (row_hnum_of_cached_queries integerGrams directData pair0972 pair0286 972 286 98 2 10 9 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0972
    pair_query0286 holo_map098 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 4 28 36 6 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query1076 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    28 4 36 100 2 24 8 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query1100 ordered_query0304 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 28 16 100 2 19 21 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2416 ordered_query1892 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 28 4 16 6 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2440 ordered_query0284 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_0972_0527 :
    rowColumnCheck integerGrams directData pair0972 527 = true :=
  row_decoded_column integerGrams directData pair0972 pair0527 527 pair_query0527.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair0527 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972
    pair0527 16 36 8 27 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0972.permutations pair_query0527.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0972 pair0527 972 527 98 2 10 8 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0972 pair_query0527
    holo_map098 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 8 27 36 70 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query1080 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    27 8 36 36 2 24 8 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query1099 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 27 16 36 2 19 21 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query2420 ordered_query1825 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 27 8 16 70 2 27 1 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2439 ordered_query0552 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0757 (by decide +kernel) )) scalar047_01)

theorem coefficient_0972_0749 :
    rowColumnCheck integerGrams directData pair0972 749 = true :=
  row_decoded_column integerGrams directData pair0972 pair0749 749 pair_query0749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair0749 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair0749 16 36 12 23 0 0 0 0 0 pair_query0972.permutations pair_query0749.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair0749 972 749 98 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query0749 holo_map098 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    12 23 36 66 2 10 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1084 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 23 12 36 32 1 30 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1095 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 23 16 32 1 16 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2424 ordered_query1557
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0660 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 12 16 66 2 25 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2435 ordered_query0820 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_0804 :
    rowColumnCheck integerGrams directData pair0972 804 = true :=
  row_decoded_column integerGrams directData pair0972 pair0804 804 pair_query0804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair0804 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair0804 16 36 13 24 0 0 0 0 0 pair_query0972.permutations pair_query0804.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair0804 972 804 98 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query0804 holo_map098 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    13 24 36 74 3 7 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1085 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 24 13 36 40 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1096 ordered_query0907 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 13 24 16 40 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2425 ordered_query1624
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 13 16 74 3 17 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2436 ordered_query0887 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_0858 :
    rowColumnCheck integerGrams directData pair0972 858 = true :=
  row_decoded_column integerGrams directData pair0972 pair0858 858 pair_query0858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair0858 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair0858 16 36 14 25 0 0 0 0 0 pair_query0972.permutations pair_query0858.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair0858 972 858 98 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query0858 holo_map098 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    14 25 36 202 3 7 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1086 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 25 14 36 168 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1097 ordered_query0974 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 14 25 16 168 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2426 ordered_query1691
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 14 16 202 3 17 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2437 ordered_query0954 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_0911 :
    rowColumnCheck integerGrams directData pair0972 911 = true :=
  row_decoded_column integerGrams directData pair0972 pair0911 911 pair_query0911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair0911 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair0911 16 36 15 26 0 0 0 0 0 pair_query0972.permutations pair_query0911.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair0911 972 911 98 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query0911 holo_map098 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    15 26 36 194 3 7 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1087 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 26 15 36 160 2 24 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1098 ordered_query1041 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 15 26 16 160 2 13 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2427 ordered_query1758
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 15 16 194 3 17 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2438 ordered_query1021 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0308 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_0972 :
    rowColumnCheck integerGrams directData pair0972 972 = true :=
  row_decoded_column integerGrams directData pair0972 pair0972 972 pair_query0972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair0972 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0972 pair0972 16 36 16 36 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0972.permutations
    pair_query0972.permutations (row_hnum_of_cached_queries integerGrams directData pair0972 pair0972 972 972 98 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0972
    pair_query0972 holo_map098 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 36 36 0 0 16 36 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query1088 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1108 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 36 16 36 98 2 20 20 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query1108 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 36 16 98 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2428 ordered_query2428 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    36 16 16 0 0 36 16 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2448 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2428 (by decide +kernel) )) scalar047_03)

theorem coefficient_0972_1165 :
    rowColumnCheck integerGrams directData pair0972 1165 = true :=
  row_decoded_column integerGrams directData pair0972 pair1165 1165 pair_query1165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair1165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair1165 16 36 20 35 0 0 0 0 0 pair_query0972.permutations pair_query1165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair1165 972 1165 98 2 10 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query1165 holo_map098 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    16 20 35 36 4 1 4 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 35 20 36 102 2 20 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1107 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 35 16 102 2 27 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2432 ordered_query2361 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 20 16 4 1 36 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2447
    ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1454 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_1210 :
    rowColumnCheck integerGrams directData pair0972 1210 = true :=
  row_decoded_column integerGrams directData pair0972 pair1210 1210 pair_query1210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair1210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair1210 16 36 21 34 0 0 0 0 0 pair_query0972.permutations pair_query1210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair1210 972 1210 98 2 10 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query1210 holo_map098 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    16 21 34 36 68 1 4 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 34 21 36 38 2 20 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1106 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 34 16 38 2 27 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2433 ordered_query2294 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 21 16 68 1 36 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query2446 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1454 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_1251 :
    rowColumnCheck integerGrams directData pair0972 1251 = true :=
  row_decoded_column integerGrams directData pair0972 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair1251 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0972 pair1251 16 36 22 30 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0972.permutations
    pair_query1251.permutations (row_hnum_of_cached_queries integerGrams directData pair0972 pair1251 972 1251 98 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0972 pair_query1251 holo_map098 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 30 36 64 1 4 6 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query1094 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0166 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 30 22 36 34 1 20 26 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1102 ordered_query1510
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0826 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 30 16 34 1 36 30 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2434 ordered_query2026 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 22 16 64 1 16 14 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2442
    ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0654 (by decide +kernel) )) scalar047_02)

theorem coefficient_0972_1980 :
    rowColumnCheck integerGrams directData pair0972 1980 = true :=
  row_decoded_column integerGrams directData pair0972 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair1980 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair1980 16 36 43 45 0 0 0 0 0 pair_query0972.permutations pair_query1980.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair1980 972 1980 98 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query1980 holo_map098 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    43 45 36 67 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1115 ordered_query3051 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 45 43 36 33 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1117 ordered_query2917 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 43 45 16 33 2 7 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2455 ordered_query3031
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 45 43 16 67 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2457 ordered_query2897 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_2175 :
    rowColumnCheck integerGrams directData pair0972 2175 = true :=
  row_decoded_column integerGrams directData pair0972 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair2175 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair2175 16 36 53 55 0 0 0 0 0 pair_query0972.permutations pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair2175 972 2175 98 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    53 55 36 83 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1125 ordered_query3721 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 55 53 36 49 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1127 ordered_query3587 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 53 55 16 49 2 7 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2465 ordered_query3701
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 55 53 16 83 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2467 ordered_query3567 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0972_2270 :
    rowColumnCheck integerGrams directData pair0972 2270 = true :=
  row_decoded_column integerGrams directData pair0972 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0972 pair2270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0972 pair2270 16 36 63 65 0 0 0 0 0 pair_query0972.permutations pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0972 pair2270 972 2270 98 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0972 pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    63 65 36 82 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1135 ordered_query4391 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 65 63 36 48 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1137 ordered_query4257 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 63 65 16 48 2 7 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2475 ordered_query4371
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 65 63 16 82 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2477 ordered_query4237 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0973_0044 :
    rowColumnCheck integerGrams directData pair0973 44 = true :=
  row_decoded_column integerGrams directData pair0973 pair0044 44 pair_query0044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair0044 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0973 pair0044 16 37 0 44 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0973.permutations
    pair_query0044.permutations (row_hnum_of_cached_queries integerGrams directData pair0973 pair0044 973 44 3 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0973
    pair_query0044 holo_map003 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 0 44 37 2 1 10 17 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1072 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0417 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 44 0 37 1 1 7 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1116 ordered_query0037 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 44 16 1 1 10 17 40 1 1 (-39631453122590399246896669950)
    (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query2479 ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0417 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 44 0 16 2 1 7 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2523 ordered_query0016
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0280 (by decide +kernel) )) scalar030_05)

theorem coefficient_0973_0973 :
    rowColumnCheck integerGrams directData pair0973 973 = true :=
  row_decoded_column integerGrams directData pair0973 pair0973 973 pair_query0973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair0973 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0973
    pair0973 16 37 16 37 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0973.permutations pair_query0973.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0973 pair0973 973 973 3 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0973 pair_query0973 holo_map003 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 37 37 0 0 16 37 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1088
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 37 16 37 3 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1109 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 16 37 16 3 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2495
    ordered_query2495 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 16 16 0 0 37 16 67
    1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2516 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2495 (by decide +kernel) )) scalar030_07)

theorem coefficient_0973_1024 :
    rowColumnCheck integerGrams directData pair0973 1024 = true :=
  row_decoded_column integerGrams directData pair0973 pair1024 1024 pair_query1024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair1024 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0973 pair1024 16 37 17 38 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0973.permutations
    pair_query1024.permutations (row_hnum_of_cached_queries integerGrams directData pair0973 pair1024 973 1024 3 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0973
    pair_query1024 holo_map003 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 38 37 8 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1089 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    38 17 37 11 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1110 ordered_query1176 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 17 38 16 11 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2496
    ordered_query2562 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 17 16 8 1 7 14 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2517 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0294
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0973_1074 :
    rowColumnCheck integerGrams directData pair0973 1074 = true :=
  row_decoded_column integerGrams directData pair0973 pair1074 1074 pair_query1074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair1074 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0973 pair1074 16 37 18 39 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0973.permutations
    pair_query1074.permutations (row_hnum_of_cached_queries integerGrams directData pair0973 pair1074 973 1074 3 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0973
    pair_query1074 holo_map003 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 39 37 136 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1090 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    39 18 37 139 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1111 ordered_query1243 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 18 39 16 139 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2497
    ordered_query2629 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 18 16 136 1 7 14 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2518 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0294
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0973_1123 :
    rowColumnCheck integerGrams directData pair0973 1123 = true :=
  row_decoded_column integerGrams directData pair0973 pair1123 1123 pair_query1123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair1123 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0973 pair1123 16 37 19 40 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0973.permutations
    pair_query1123.permutations (row_hnum_of_cached_queries integerGrams directData pair0973 pair1123 973 1123 3 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0973
    pair_query1123 holo_map003 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 40 37 128 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1091 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    40 19 37 131 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1112 ordered_query1310 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 19 40 16 131 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2498
    ordered_query2696 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 19 16 128 1 7 14 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2519 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0294
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0973_1171 :
    rowColumnCheck integerGrams directData pair0973 1171 = true :=
  row_decoded_column integerGrams directData pair0973 pair1171 1171 pair_query1171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair1171 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0973 pair1171 16 37 20 41 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0973.permutations
    pair_query1171.permutations (row_hnum_of_cached_queries integerGrams directData pair0973 pair1171 973 1171 3 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0973
    pair_query1171 holo_map003 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 41 37 4 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1092 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    41 20 37 7 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1113 ordered_query1377 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 20 41 16 7 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2499
    ordered_query2763 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 20 16 4 1 7 14 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2520 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0294
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0973_1218 :
    rowColumnCheck integerGrams directData pair0973 1218 = true :=
  row_decoded_column integerGrams directData pair0973 pair1218 1218 pair_query1218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair1218 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0973 pair1218 16 37 21 42 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0973.permutations
    pair_query1218.permutations (row_hnum_of_cached_queries integerGrams directData pair0973 pair1218 973 1218 3 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0973
    pair_query1218 holo_map003 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 42 37 68 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1093 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    42 21 37 71 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1114 ordered_query1444 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 21 42 16 71 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2500
    ordered_query2830 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 21 16 68 1 7 14 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2521 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0294
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0973_1264 :
    rowColumnCheck integerGrams directData pair0973 1264 = true :=
  row_decoded_column integerGrams directData pair0973 pair1264 1264 pair_query1264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair1264 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0973 pair1264 16 37 22 43 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0973.permutations
    pair_query1264.permutations (row_hnum_of_cached_queries integerGrams directData pair0973 pair1264 973 1264 3 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0973
    pair_query1264 holo_map003 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 43 37 64 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1094 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    43 22 37 67 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1115 ordered_query1511 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 22 43 16 67 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2501
    ordered_query2897 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 22 16 64 1 7 14 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2522 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0294
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0973_1311 :
    rowColumnCheck integerGrams directData pair0973 1311 = true :=
  row_decoded_column integerGrams directData pair0973 pair1311 1311 pair_query1311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair1311 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0973 pair1311 16 37 23 46 0 0 0 0 0 pair_query0973.permutations pair_query1311.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0973 pair1311 973 1311 3 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0973 pair_query1311 holo_map003 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 23
    46 37 32 1 30 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1095 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1217 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 46 23 37 35 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1118 ordered_query1578 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 23 46 16 35 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2502 ordered_query3098
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 46 23 16 32 1 7 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2525 ordered_query1557 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0300 (by decide +kernel) )) scalar065_10)

theorem coefficient_0973_1590 :
    rowColumnCheck integerGrams directData pair0973 1590 = true :=
  row_decoded_column integerGrams directData pair0973 pair1590 1590 pair_query1590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair1590 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0973 pair1590 16 37 30 45 0 0 0 0 0 pair_query0973.permutations pair_query1590.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0973 pair1590 973 1590 3 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0973 pair_query1590 holo_map003 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 30
    45 37 34 1 20 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1102 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0817 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 45 30 37 33 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1117 ordered_query2047 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 30 45 16 33 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2509 ordered_query3031
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 45 30 16 34 1 7 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2524 ordered_query2026 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0310 (by decide +kernel) )) scalar065_10)

theorem coefficient_0973_2085 :
    rowColumnCheck integerGrams directData pair0973 2085 = true :=
  row_decoded_column integerGrams directData pair0973 pair2085 2085 pair_query2085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair2085 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0973 pair2085 16 37 47 64 0 0 0 0 0 pair_query0973.permutations pair_query2085.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0973 pair2085 973 2085 3 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0973 pair_query2085 holo_map003 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 47
    64 37 19 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1119 ordered_query4325 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 47 37 16 1 7 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1136 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 64 16 16 1 30 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2526 ordered_query4304
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 64 47 16 19 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2543 ordered_query3165 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0973_2190 :
    rowColumnCheck integerGrams directData pair0973 2190 = true :=
  row_decoded_column integerGrams directData pair0973 pair2190 2190 pair_query2190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair2190 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0973 pair2190 16 37 54 57 0 0 0 0 0 pair_query0973.permutations pair_query2190.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0973 pair2190 973 2190 3 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0973 pair_query2190 holo_map003 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 54
    57 37 17 1 7 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1126 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0310 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 57 54 37 18 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1129 ordered_query3655 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 54 57 16 18 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2533 ordered_query3835
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 54 16 17 1 20 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2536 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0817 (by decide +kernel) )) scalar065_10)

theorem coefficient_0973_2211 :
    rowColumnCheck integerGrams directData pair0973 2211 = true :=
  row_decoded_column integerGrams directData pair0973 pair2211 2211 pair_query2211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair2211 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0973 pair2211 16 37 55 66 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0973.permutations
    pair_query2211.permutations (row_hnum_of_cached_queries integerGrams directData pair0973 pair2211 973 2211 3 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0973
    pair_query2211 holo_map003 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 55 66 37 49 2 9 25 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1127 ordered_query4459 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 66 55 37 50 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1138 ordered_query3722
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 55 66 16 50 2 24 19 28 (-1) (-1)
    (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2534 ordered_query4438 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 66 55 16 49 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
    ordered_query2545 ordered_query3701 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0973_2221 :
    rowColumnCheck integerGrams directData pair0973 2221 = true :=
  row_decoded_column integerGrams directData pair0973 pair2221 2221 pair_query2221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0973 pair2221 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0973
    pair2221 16 37 56 65 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0973.permutations pair_query2221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0973 pair2221 973 2221 3 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0973 pair_query2221 holo_map003
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 56 65 37 51 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1128 ordered_query4392 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 65
    56 37 48 2 9 21 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1137 ordered_query3789 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 56 65 16 48 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423
    IntegerQuarticData.mixed2 ordered_query2535 ordered_query4371 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 65 56 16 51 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2544 ordered_query3768 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_00)

theorem coefficient_0974_0110 :
    rowColumnCheck integerGrams directData pair0974 110 = true :=
  row_decoded_column integerGrams directData pair0974 pair0110 110 pair_query0110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair0110 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0974
    pair0110 16 38 1 44 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0974.permutations pair_query0110.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0974 pair0110 974 110 11 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0974 pair_query0110 holo_map011
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 1 44 38 10 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query1073 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 44 1 38 1 1 7 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1116 ordered_query0105 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 1 44 16 1 1 11 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2547
    ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 1 16 10 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2590 ordered_query0083 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0974_0974 :
    rowColumnCheck integerGrams directData pair0974 974 = true :=
  row_decoded_column integerGrams directData pair0974 pair0974 974 pair_query0974.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair0974 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0974 pair0974 16 38 16 38 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0974.permutations
    pair_query0974.permutations (row_hnum_of_cached_queries integerGrams directData pair0974 pair0974 974 974 11 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0974
    pair_query0974 holo_map011 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 38 38 0 0 16 38 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1088 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1110 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 38 16 38 11 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query1110 ordered_query1110 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 16 38 16 11 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2562 ordered_query2562 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    38 16 16 0 0 38 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2584 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2562 (by decide +kernel) )) scalar030_06)

theorem coefficient_0974_1023 :
    rowColumnCheck integerGrams directData pair0974 1023 = true :=
  row_decoded_column integerGrams directData pair0974 pair1023 1023 pair_query1023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair1023 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0974
    pair1023 16 38 17 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0974.permutations pair_query1023.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0974 pair1023 974 1023 11 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0974 pair_query1023 holo_map011
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 37 38 8 1 4 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query1089 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 37 17 38 3 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1109 ordered_query1177 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 17 37 16 3 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2563
    ordered_query2495 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 17 16 8 1 17 14 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2583 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0974_1075 :
    rowColumnCheck integerGrams directData pair0974 1075 = true :=
  row_decoded_column integerGrams directData pair0974 pair1075 1075 pair_query1075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair1075 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0974 pair1075 16 38 18 40 0 0 0 0 0 pair_query0974.permutations pair_query1075.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0974 pair1075 974 1075 11 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0974 pair_query1075 holo_map011 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18
    40 38 136 1 4 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 40 18 38 131 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1112 ordered_query1244 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 18 40 16 131 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2564 ordered_query2696 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 18 16 136 1 27 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2586 ordered_query1222
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0974_1122 :
    rowColumnCheck integerGrams directData pair0974 1122 = true :=
  row_decoded_column integerGrams directData pair0974 pair1122 1122 pair_query1122.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair1122 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0974 pair1122 16 38 19 39 0 0 0 0 0 pair_query0974.permutations pair_query1122.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0974 pair1122 974 1122 11 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0974 pair_query1122 holo_map011 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19
    39 38 128 1 4 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 39 19 38 139 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1111 ordered_query1311 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 19 39 16 139 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2565 ordered_query2629 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 19 16 128 1 37 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2585 ordered_query1289
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) )) scalar065_10)

theorem coefficient_0974_1354 :
    rowColumnCheck integerGrams directData pair0974 1354 = true :=
  row_decoded_column integerGrams directData pair0974 pair1354 1354 pair_query1354.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair1354 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0974 pair1354 16 38 24 46 0 0 0 0 0 pair_query0974.permutations pair_query1354.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0974 pair1354 974 1354 11 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0974 pair_query1354 holo_map011 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 24
    46 38 40 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1096 ordered_query3120 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 46 24 38 35 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1118 ordered_query1646 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 24 46 16 35 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2570 ordered_query3098
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 46 24 16 40 2 5 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2592 ordered_query1624 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0974_1626 :
    rowColumnCheck integerGrams directData pair0974 1626 = true :=
  row_decoded_column integerGrams directData pair0974 pair1626 1626 pair_query1626.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair1626 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0974 pair1626 16 38 31 45 0 0 0 0 0 pair_query0974.permutations pair_query1626.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0974 pair1626 974 1626 11 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0974 pair_query1626 holo_map011 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 31
    45 38 42 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1103 ordered_query3053 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 45 31 38 33 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1117 ordered_query2115 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 31 45 16 33 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2577 ordered_query3031
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 45 31 16 42 2 5 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2591 ordered_query2093 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0974_2104 :
    rowColumnCheck integerGrams directData pair0974 2104 = true :=
  row_decoded_column integerGrams directData pair0974 pair2104 2104 pair_query2104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair2104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0974 pair2104 16 38 48 64 0 0 0 0 0 pair_query0974.permutations pair_query2104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0974 pair2104 974 2104 11 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0974 pair_query2104 holo_map011 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 48
    64 38 27 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1120 ordered_query4326 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 48 38 16 1 7 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1136 ordered_query3254 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 48 64 16 16 1 31 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2594 ordered_query4304
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 64 48 16 27 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2610 ordered_query3232 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0974_2191 :
    rowColumnCheck integerGrams directData pair0974 2191 = true :=
  row_decoded_column integerGrams directData pair0974 pair2191 2191 pair_query2191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0974 pair2191 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0974 pair2191 16 38 54 58 0 0 0 0 0 pair_query0974.permutations pair_query2191.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0974 pair2191 974 2191 11 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0974 pair_query2191 holo_map011 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 54
    58 38 17 1 7 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1126 ordered_query3924 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 58 54 38 26 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1130 ordered_query3656 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 54 58 16 26 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2600 ordered_query3902
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 58 54 16 17 1 21 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2604 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0857 (by decide +kernel) )) scalar065_10)

theorem coefficient_0975_0175 :
    rowColumnCheck integerGrams directData pair0975 175 = true :=
  row_decoded_column integerGrams directData pair0975 pair0175 175 pair_query0175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair0175 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0975
    pair0175 16 39 2 44 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0975.permutations pair_query0175.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0975 pair0175 975 175 139 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0975 pair_query0175 holo_map139
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 2 44 39 138 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query1074 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 44 2 39 1 1 7 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1116 ordered_query0173 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 2 44 16 1 1 12 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2615
    ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 2 16 138 2 5 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2657 ordered_query0150 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0975_0975 :
    rowColumnCheck integerGrams directData pair0975 975 = true :=
  row_decoded_column integerGrams directData pair0975 pair0975 975 pair_query0975.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair0975 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0975 pair0975 16 39 16 39 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0975.permutations
    pair_query0975.permutations (row_hnum_of_cached_queries integerGrams directData pair0975 pair0975 975 975 139 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0975
    pair_query0975 holo_map139 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 39 39 0 0 16 39 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1088 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1111 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 39 16 39 139 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query1111 ordered_query1111 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 16 39 16 139 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2629 ordered_query2629 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    39 16 16 0 0 39 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2652 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2629 (by decide +kernel) )) scalar030_06)

theorem coefficient_0975_1026 :
    rowColumnCheck integerGrams directData pair0975 1026 = true :=
  row_decoded_column integerGrams directData pair0975 pair1026 1026 pair_query1026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair1026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0975 pair1026 16 39 17 40 0 0 0 0 0 pair_query0975.permutations pair_query1026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0975 pair1026 975 1026 139 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0975 pair_query1026 holo_map139 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    17 40 39 8 1 4 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1089 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 40 17 39 131 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1112 ordered_query1178 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 17 40 16 131 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2630 ordered_query2696 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 17 16 8 1 27 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2653 ordered_query1155 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0975_1072 :
    rowColumnCheck integerGrams directData pair0975 1072 = true :=
  row_decoded_column integerGrams directData pair0975 pair1072 1072 pair_query1072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair1072 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0975
    pair1072 16 39 18 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0975.permutations pair_query1072.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0975 pair1072 975 1072 139 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0975 pair_query1072 holo_map139
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 37 39 136 1 4 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query1090 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 37 18 39 3 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1109 ordered_query1245 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 18 37 16 3 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2631
    ordered_query2495 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 18 16 136 1 17 14
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2650 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0975_1121 :
    rowColumnCheck integerGrams directData pair0975 1121 = true :=
  row_decoded_column integerGrams directData pair0975 pair1121 1121 pair_query1121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair1121 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0975 pair1121 16 39 19 38 0 0 0 0 0 pair_query0975.permutations pair_query1121.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0975 pair1121 975 1121 139 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0975 pair_query1121 holo_map139 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    19 38 39 128 1 4 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 38 19 39 11 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1110 ordered_query1312 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 19 38 16 11 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2632 ordered_query2562 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 19 16 128 1 27 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2651 ordered_query1289
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0975_1396 :
    rowColumnCheck integerGrams directData pair0975 1396 = true :=
  row_decoded_column integerGrams directData pair0975 pair1396 1396 pair_query1396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair1396 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0975 pair1396 16 39 25 46 0 0 0 0 0 pair_query0975.permutations pair_query1396.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0975 pair1396 975 1396 139 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0975 pair_query1396 holo_map139 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 25
    46 39 168 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1097 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 46 25 39 35 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1118 ordered_query1714 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 25 46 16 35 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2638 ordered_query3098
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 46 25 16 168 2 5 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2659 ordered_query1691 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0975_1661 :
    rowColumnCheck integerGrams directData pair0975 1661 = true :=
  row_decoded_column integerGrams directData pair0975 pair1661 1661 pair_query1661.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair1661 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0975 pair1661 16 39 32 45 0 0 0 0 0 pair_query0975.permutations pair_query1661.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0975 pair1661 975 1661 139 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0975 pair_query1661 holo_map139 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 32
    45 39 170 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1104 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 45 32 39 33 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1117 ordered_query2183 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 32 45 16 33 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2645 ordered_query3031
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 32 16 170 2 5 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2658 ordered_query2160 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0975_2122 :
    rowColumnCheck integerGrams directData pair0975 2122 = true :=
  row_decoded_column integerGrams directData pair0975 pair2122 2122 pair_query2122.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair2122 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0975 pair2122 16 39 49 64 0 0 0 0 0 pair_query0975.permutations pair_query2122.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0975 pair2122 975 2122 139 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0975 pair_query2122 holo_map139 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 49
    64 39 155 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1121 ordered_query4327 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 49 39 16 1 7 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1136 ordered_query3322 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 49 64 16 16 1 32 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2662 ordered_query4304
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 64 49 16 155 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2677 ordered_query3299 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0975_2192 :
    rowColumnCheck integerGrams directData pair0975 2192 = true :=
  row_decoded_column integerGrams directData pair0975 pair2192 2192 pair_query2192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0975 pair2192 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0975 pair2192 16 39 54 59 0 0 0 0 0 pair_query0975.permutations pair_query2192.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0975 pair2192 975 2192 139 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0975 pair_query2192 holo_map139 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 54
    59 39 17 1 7 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1126 ordered_query3992 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 59 54 39 154 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1131 ordered_query3657 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 54 59 16 154 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2667 ordered_query3969
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 59 54 16 17 1 22 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2672 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0897 (by decide +kernel) )) scalar065_10)

theorem coefficient_0976_0239 :
    rowColumnCheck integerGrams directData pair0976 239 = true :=
  row_decoded_column integerGrams directData pair0976 pair0239 239 pair_query0239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair0239 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0976
    pair0239 16 40 3 44 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0976.permutations pair_query0239.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0976 pair0239 976 239 131 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0976 pair_query0239 holo_map131
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 3 44 40 130 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query1075 ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 44 3 40 1 1 7 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1116 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 44 16 1 1 13 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2683
    ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44 3 16 130 2 5 1 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2724 ordered_query0217 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0976_0976 :
    rowColumnCheck integerGrams directData pair0976 976 = true :=
  row_decoded_column integerGrams directData pair0976 pair0976 976 pair_query0976.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair0976 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0976 pair0976 16 40 16 40 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0976.permutations
    pair_query0976.permutations (row_hnum_of_cached_queries integerGrams directData pair0976 pair0976 976 976 131 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0976
    pair_query0976 holo_map131 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 40 40 0 0 16 40 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1088 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1112 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 40 16 40 131 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query1112 ordered_query1112 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 16 40 16 131 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2696 ordered_query2696 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    40 16 16 0 0 40 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2720 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2696 (by decide +kernel) )) scalar030_06)

theorem coefficient_0976_1025 :
    rowColumnCheck integerGrams directData pair0976 1025 = true :=
  row_decoded_column integerGrams directData pair0976 pair1025 1025 pair_query1025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair1025 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0976 pair1025 16 40 17 39 0 0 0 0 0 pair_query0976.permutations pair_query1025.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0976 pair1025 976 1025 131 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0976 pair_query1025 holo_map131 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    17 39 40 8 1 4 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1089 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 39 17 40 139 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1111 ordered_query1179 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 17 39 16 139 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2697 ordered_query2629 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 17 16 8 1 37 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2719 ordered_query1155 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) )) scalar065_10)

theorem coefficient_0976_1073 :
    rowColumnCheck integerGrams directData pair0976 1073 = true :=
  row_decoded_column integerGrams directData pair0976 pair1073 1073 pair_query1073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair1073 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0976 pair1073 16 40 18 38 0 0 0 0 0 pair_query0976.permutations pair_query1073.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0976 pair1073 976 1073 131 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0976 pair_query1073 holo_map131 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    18 38 40 136 1 4 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 38 18 40 11 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1110 ordered_query1246 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 18 38 16 11 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2698 ordered_query2562 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 18 16 136 1 37 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2718 ordered_query1222
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) )) scalar065_10)

theorem coefficient_0976_1120 :
    rowColumnCheck integerGrams directData pair0976 1120 = true :=
  row_decoded_column integerGrams directData pair0976 pair1120 1120 pair_query1120.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair1120 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0976
    pair1120 16 40 19 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0976.permutations pair_query1120.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0976 pair1120 976 1120 131 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0976 pair_query1120 holo_map131
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 37 40 128 1 4 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query1091 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 37 19 40 3 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1109 ordered_query1313 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 19 37 16 3 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2699
    ordered_query2495 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 19 16 128 1 17 14
    40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2717 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0976_1437 :
    rowColumnCheck integerGrams directData pair0976 1437 = true :=
  row_decoded_column integerGrams directData pair0976 pair1437 1437 pair_query1437.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair1437 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0976 pair1437 16 40 26 46 0 0 0 0 0 pair_query0976.permutations pair_query1437.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0976 pair1437 976 1437 131 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0976 pair_query1437 holo_map131 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 26
    46 40 160 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1098 ordered_query3122 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 46 26 40 35 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1118 ordered_query1782 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 26 46 16 35 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2706 ordered_query3098
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 46 26 16 160 2 5 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2726 ordered_query1758 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0976_1695 :
    rowColumnCheck integerGrams directData pair0976 1695 = true :=
  row_decoded_column integerGrams directData pair0976 pair1695 1695 pair_query1695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair1695 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0976 pair1695 16 40 33 45 0 0 0 0 0 pair_query0976.permutations pair_query1695.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0976 pair1695 976 1695 131 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0976 pair_query1695 holo_map131 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 33
    45 40 162 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1105 ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 45 33 40 33 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1117 ordered_query2251 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 33 45 16 33 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2713 ordered_query3031
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45 33 16 162 2 5 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2725 ordered_query2227 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0976_2139 :
    rowColumnCheck integerGrams directData pair0976 2139 = true :=
  row_decoded_column integerGrams directData pair0976 pair2139 2139 pair_query2139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair2139 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0976 pair2139 16 40 50 64 0 0 0 0 0 pair_query0976.permutations pair_query2139.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0976 pair2139 976 2139 131 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0976 pair_query2139 holo_map131 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 50
    64 40 147 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1122 ordered_query4328 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 50 40 16 1 7 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1136 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 64 16 16 1 33 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2730 ordered_query4304
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1337 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 64 50 16 147 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2744 ordered_query3366 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0976_2193 :
    rowColumnCheck integerGrams directData pair0976 2193 = true :=
  row_decoded_column integerGrams directData pair0976 pair2193 2193 pair_query2193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0976 pair2193 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0976 pair2193 16 40 54 60 0 0 0 0 0 pair_query0976.permutations pair_query2193.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0976 pair2193 976 2193 131 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0976 pair_query2193 holo_map131 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 54
    60 40 17 1 7 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1126 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0313 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 60 54 40 146 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1132 ordered_query3658 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 54 60 16 146 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2734 ordered_query4036
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 54 16 17 1 23 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2740 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0937 (by decide +kernel) )) scalar065_10)

theorem coefficient_0977_0302 :
    rowColumnCheck integerGrams directData pair0977 302 = true :=
  row_decoded_column integerGrams directData pair0977 pair0302 302 pair_query0302.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair0302 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0977
    pair0302 16 41 4 44 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0977.permutations pair_query0302.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0977 pair0302 977 302 7 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0977 pair_query0302 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 4 44 41 6 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query1076 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 44 4 41 1 1 7 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1116 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4 44 16 1 1 14 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2751
    ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0577 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 4 16 6 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2791 ordered_query0284 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0977_0977 :
    rowColumnCheck integerGrams directData pair0977 977 = true :=
  row_decoded_column integerGrams directData pair0977 pair0977 977 pair_query0977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair0977 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0977 pair0977 16 41 16 41 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0977.permutations
    pair_query0977.permutations (row_hnum_of_cached_queries integerGrams directData pair0977 pair0977 977 977 7 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0977
    pair_query0977 holo_map007 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 41 41 0 0 16 41 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1088 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1113 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 41 16 41 7 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query1113 ordered_query1113 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 16 41 16 7 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2763 ordered_query2763 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    41 16 16 0 0 41 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2788 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2763 (by decide +kernel) )) scalar030_06)

theorem coefficient_0977_1167 :
    rowColumnCheck integerGrams directData pair0977 1167 = true :=
  row_decoded_column integerGrams directData pair0977 pair1167 1167 pair_query1167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1167 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0977
    pair1167 16 41 20 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0977.permutations pair_query1167.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0977 pair1167 977 1167 7 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1167 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 37 41 4 1 4 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query1092 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 37 20 41 3 2 1 5 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1109 ordered_query1381 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 20 37 16 3 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2767
    ordered_query2495 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 20 16 4 1 17 14 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2784 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0977_1219 :
    rowColumnCheck integerGrams directData pair0977 1219 = true :=
  row_decoded_column integerGrams directData pair0977 pair1219 1219 pair_query1219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0977 pair1219 16 41 21 43 0 0 0 0 0 pair_query0977.permutations pair_query1219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0977 pair1219 977 1219 7 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1219 holo_map007 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 43
    41 68 1 4 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 43 21 41 67 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1115 ordered_query1448 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 21 43 16 67 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2768 ordered_query2897 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 21 16 68 1 27 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query1423
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0977_1263 :
    rowColumnCheck integerGrams directData pair0977 1263 = true :=
  row_decoded_column integerGrams directData pair0977 pair1263 1263 pair_query1263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1263 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0977 pair1263 16 41 22 42 0 0 0 0 0 pair_query0977.permutations pair_query1263.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0977 pair1263 977 1263 7 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1263 holo_map007 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 42
    41 64 1 4 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0187 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 42 22 41 71 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1114 ordered_query1515 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 22 42 16 71 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2769 ordered_query2830 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 22 16 64 1 37 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query1490
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) )) scalar065_10)

theorem coefficient_0977_1477 :
    rowColumnCheck integerGrams directData pair0977 1477 = true :=
  row_decoded_column integerGrams directData pair0977 pair1477 1477 pair_query1477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1477 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0977 pair1477 16 41 27 46 0 0 0 0 0 pair_query0977.permutations pair_query1477.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0977 pair1477 977 1477 7 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1477 holo_map007 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 27 46
    41 36 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1099 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 46 27 41 35 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1118 ordered_query1850 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 27 46 16 35 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2774 ordered_query3098
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 46 27 16 36 2 5 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2793 ordered_query1825 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0977_1728 :
    rowColumnCheck integerGrams directData pair0977 1728 = true :=
  row_decoded_column integerGrams directData pair0977 pair1728 1728 pair_query1728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair1728 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0977 pair1728 16 41 34 45 0 0 0 0 0 pair_query0977.permutations pair_query1728.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0977 pair1728 977 1728 7 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0977 pair_query1728 holo_map007 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 34 45
    41 38 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1106 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 45 34 41 33 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1117 ordered_query2319 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 34 45 16 33 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2781 ordered_query3031
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 34 16 38 2 5 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2792 ordered_query2294 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )) scalar065_10)

theorem coefficient_0977_2155 :
    rowColumnCheck integerGrams directData pair0977 2155 = true :=
  row_decoded_column integerGrams directData pair0977 pair2155 2155 pair_query2155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair2155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0977 pair2155 16 41 51 64 0 0 0 0 0 pair_query0977.permutations pair_query2155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0977 pair2155 977 2155 7 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0977 pair_query2155 holo_map007 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 51 64
    41 23 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1123 ordered_query4329 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 64 51 41 16 1 7 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1136 ordered_query3458 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 51 64 16 16 1 34 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query4304 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 64 51 16 23 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query2811 ordered_query3433 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0977_2194 :
    rowColumnCheck integerGrams directData pair0977 2194 = true :=
  row_decoded_column integerGrams directData pair0977 pair2194 2194 pair_query2194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0977 pair2194 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0977 pair2194 16 41 54 61 0 0 0 0 0 pair_query0977.permutations pair_query2194.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0977 pair2194 977 2194 7 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0977 pair_query2194 holo_map007 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 54 61
    41 17 1 7 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1126 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0314 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 61 54 41 22 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1133 ordered_query3659 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 54 61 16 22 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2801 ordered_query4103
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61 54 16 17 1 24 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2808 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0977 (by decide +kernel) )) scalar065_10)

theorem coefficient_0978_0544 :
    rowColumnCheck integerGrams directData pair0978 544 = true :=
  row_decoded_column integerGrams directData pair0978 pair0544 544 pair_query0544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0978 pair0544 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0978
    pair0544 16 42 8 44 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0978.permutations pair_query0544.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0978 pair0544 978 544 71 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0978 pair_query0544 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 8 44 42 70 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query1080 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 44 8 42 1 1 7 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1116 ordered_query0578 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 8 44 16 1 1 15 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2822
    ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 8 16 70 2 5 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2858 ordered_query0552 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) )) scalar030_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
