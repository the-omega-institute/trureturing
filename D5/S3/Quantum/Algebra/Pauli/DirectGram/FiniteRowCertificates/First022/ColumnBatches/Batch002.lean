/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch002.coefficient_1251_0804
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1251_0804 :
    rowColumnCheck integerGrams directData pair1251 804 = true :=
  row_decoded_column integerGrams directData pair1251 pair0804 804 pair_query0804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0804 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair0804 22 30 13 24 0 0 0 0 0 pair_query1251.permutations pair_query0804.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair0804 1251 804 98 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0804 holo_map098 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    13 24 30 10 2 13 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1487 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 24 13 30 104 3 17 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1498 ordered_query0901 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 13 24 22 104 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 24 13 22 10 2 24 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2034 ordered_query0893 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_1251_0858 :
    rowColumnCheck integerGrams directData pair1251 858 = true :=
  row_decoded_column integerGrams directData pair1251 pair0858 858 pair_query0858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0858 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair0858 22 30 14 25 0 0 0 0 0 pair_query1251.permutations pair_query0858.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair0858 1251 858 98 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0858 holo_map098 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    14 25 30 138 2 13 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1488 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 25 14 30 232 3 17 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1499 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14 25 22 232 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 25 14 22 138 2 24 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2035 ordered_query0960 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_1251_0911 :
    rowColumnCheck integerGrams directData pair1251 911 = true :=
  row_decoded_column integerGrams directData pair1251 pair0911 911 pair_query0911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0911 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair0911 22 30 15 26 0 0 0 0 0 pair_query1251.permutations pair_query0911.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair0911 1251 911 98 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query0911 holo_map098 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    15 26 30 130 2 13 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1489 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0385 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 26 15 30 224 3 17 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1500 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15 26 22 224 3 7 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 15 22 130 2 24 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2036 ordered_query1027 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0676 (by decide +kernel) )) scalar065_10)

theorem coefficient_1251_0972 :
    rowColumnCheck integerGrams directData pair1251 972 = true :=
  row_decoded_column integerGrams directData pair1251 pair0972 972 pair_query0972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair0972 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1251 pair0972 22 30 16 36 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1251.permutations
    pair_query0972.permutations (row_hnum_of_cached_queries integerGrams directData pair1251 pair0972 1251 972 98 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1251 pair_query0972 holo_map098 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 36 30 64 1 14 16 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1490 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 36 16 30 34 1 26 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1510 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 36 22 34 1 30 36 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2026 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 16 22 64 1 6 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2046
    ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0244 (by decide +kernel) )) scalar056_09)

theorem coefficient_1251_1165 :
    rowColumnCheck integerGrams directData pair1251 1165 = true :=
  row_decoded_column integerGrams directData pair1251 pair1165 1165 pair_query1165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair1165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair1165 22 30 20 35 0 0 0 0 0 pair_query1251.permutations pair_query1165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair1165 1251 1165 98 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query1165 holo_map098 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 20 35 30 68 1 34 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1376 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 35 20 30 38 2 23 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1509 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20 35 22 38 2 24 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query2367 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 20 22 68 1 6 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2045 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1251_1210 :
    rowColumnCheck integerGrams directData pair1251 1210 = true :=
  row_decoded_column integerGrams directData pair1251 pair1210 1210 pair_query1210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair1210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair1210 22 30 21 34 0 0 0 0 0 pair_query1251.permutations pair_query1210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair1210 1251 1210 98 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query1210 holo_map098 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 21 34 30 4 1 34 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1376 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 34 21 30 102 2 23 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1508 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21 34 22 102 2 24 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query2300 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0698 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 21 22 4 1 6 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044
    ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1251_1251 :
    rowColumnCheck integerGrams directData pair1251 1251 = true :=
  row_decoded_column integerGrams directData pair1251 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair1251 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1251 pair1251 22 30 22 30 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1251.permutations
    pair_query1251.permutations (row_hnum_of_cached_queries integerGrams directData pair1251 pair1251 1251 1251 98 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1251 pair_query1251 holo_map098 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 30 30 0 0 22 30 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1496 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1504 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 30 22 30 98 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1504 ordered_query1504 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22 30 22 98 2 24 24 28 (-1) (-1) 63739462047788371925818057320
    63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2032 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 30 22 22 0 0 30 22 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2040 ordered_query1496
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2032 (by decide +kernel) )) scalar056_14)

theorem coefficient_1251_1980 :
    rowColumnCheck integerGrams directData pair1251 1980 = true :=
  row_decoded_column integerGrams directData pair1251 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair1980 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair1980 22 30 43 45 0 0 0 0 0 pair_query1251.permutations pair_query1980.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair1980 1251 1980 98 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query1980 holo_map098 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 43 45 30 3 2 7 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1517 ordered_query3045 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 45 43 30 97 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1519 ordered_query2911 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 43 45 22 97 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2053 ordered_query3037
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 45 43 22 3 2 9 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2055 ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )) scalar065_10)

theorem coefficient_1251_2175 :
    rowColumnCheck integerGrams directData pair1251 2175 = true :=
  row_decoded_column integerGrams directData pair1251 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair2175 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair2175 22 30 53 55 0 0 0 0 0 pair_query1251.permutations pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair2175 1251 2175 98 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 53 55 30 19 2 7 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1527 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 55 53 30 113 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1529 ordered_query3581 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 53 55 22 113 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2063 ordered_query3707
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 55 53 22 19 2 9 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2065 ordered_query3573 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )) scalar065_10)

theorem coefficient_1251_2270 :
    rowColumnCheck integerGrams directData pair1251 2270 = true :=
  row_decoded_column integerGrams directData pair1251 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1251 pair2270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1251 pair2270 22 30 63 65 0 0 0 0 0 pair_query1251.permutations pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1251 pair2270 1251 2270 98 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1251 pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 63 65 30 18 2 7 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1537 ordered_query4385 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 65 63 30 112 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1539 ordered_query4251 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 63 65 22 112 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2073 ordered_query4377
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 65 63 22 18 2 9 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2075 ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )) scalar065_10)

theorem coefficient_1252_0095 :
    rowColumnCheck integerGrams directData pair1252 95 = true :=
  row_decoded_column integerGrams directData pair1252 pair0095 95 pair_query0095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair0095 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1252 pair0095 22 31 1 29 0 0 0 0 0 pair_query1252.permutations pair_query0095.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1252 pair0095 1252 95 106 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1252 pair_query0095 holo_map106 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 1
    29 31 74 3 11 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1475 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 1 31 32 1 36 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1441 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 29 22 32 1 11 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 29 1 22 74 3 16 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2106 ordered_query0089 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1252_0348 :
    rowColumnCheck integerGrams directData pair1252 348 = true :=
  row_decoded_column integerGrams directData pair1252 pair0348 348 pair_query0348.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair0348 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1252
    pair0348 22 31 5 28 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1252.permutations pair_query0348.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1252 pair0348 1252 348 106 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1252 pair_query0348
    holo_map106 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 5 28 31 78 3 13 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1479 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    28 5 31 36 2 27 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1502 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 28 22 36 2 11 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2082 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 28 5 22 78 3 16 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2105 ordered_query0357 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_05)

theorem coefficient_1252_0585 :
    rowColumnCheck integerGrams directData pair1252 585 = true :=
  row_decoded_column integerGrams directData pair1252 pair0585 585 pair_query0585.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair0585 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1252 pair0585 22 31 9 27 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1252.permutations
    pair_query0585.permutations (row_hnum_of_cached_queries integerGrams directData pair1252 pair0585 1252 585 106 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1252
    pair_query0585 holo_map106 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 9 27 31 14 3 13 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1483 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    27 9 31 100 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1501 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 27 22 100 2 11 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2086 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 27 9 22 14 3 16 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2104 ordered_query0625 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_1252_0750 :
    rowColumnCheck integerGrams directData pair1252 750 = true :=
  row_decoded_column integerGrams directData pair1252 pair0750 750 pair_query0750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair0750 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1252 pair0750 22 31 12 24 0 0 0 0 0 pair_query1252.permutations pair_query0750.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1252 pair0750 1252 750 106 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1252 pair_query0750 holo_map106 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 24 31 2 1 16 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0661 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 24 12 31 104 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1498 ordered_query0835 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 12 24 22 104 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2089 ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 12 22 2 1 31 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query0826
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1246 (by decide +kernel) )) scalar065_10)

theorem coefficient_1252_0803 :
    rowColumnCheck integerGrams directData pair1252 803 = true :=
  row_decoded_column integerGrams directData pair1252 pair0803 803 pair_query0803.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair0803 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1252 pair0803 22 31 13 23 0 0 0 0 0 pair_query1252.permutations pair_query0803.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1252 pair0803 1252 803 106 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1252 pair_query0803 holo_map106 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    13 23 31 10 2 13 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1487 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 23 13 31 96 2 25 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 23 22 96 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2090 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 23 13 22 10 2 25 4 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2100 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )) scalar065_10)

theorem coefficient_1252_0859 :
    rowColumnCheck integerGrams directData pair1252 859 = true :=
  row_decoded_column integerGrams directData pair1252 pair0859 859 pair_query0859.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair0859 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1252 pair0859 22 31 14 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1252.permutations
    pair_query0859.permutations (row_hnum_of_cached_queries integerGrams directData pair1252 pair0859 1252 859 106 3 8 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1252
    pair_query0859 holo_map106 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 14 26 31 138 2 13 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1488 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    26 14 31 224 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1500 ordered_query0969 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 14 26 22 224 3 10 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2091 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    26 14 22 138 2 26 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2103 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0732 (by decide +kernel) )) scalar056_02)

theorem coefficient_1252_0910 :
    rowColumnCheck integerGrams directData pair1252 910 = true :=
  row_decoded_column integerGrams directData pair1252 pair0910 910 pair_query0910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair0910 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1252
    pair0910 22 31 15 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1252.permutations pair_query0910.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1252 pair0910 1252 910 106 3 8 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1252 pair_query0910 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 25 31 130 2 13 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1489 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 25 15 31 232 3 17 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1499 ordered_query1036 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0310
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 15 25 22 232 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2092 ordered_query1697
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 15 22 130 2 27 4 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2102 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) )) scalar056_06)

theorem coefficient_1252_1022 :
    rowColumnCheck integerGrams directData pair1252 1022 = true :=
  row_decoded_column integerGrams directData pair1252 pair1022 1022 pair_query1022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair1022 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1252
    pair1022 22 31 17 36 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1252.permutations pair_query1022.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1252 pair1022 1252 1022 106 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1252 pair_query1022
    holo_map106 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 36 31 72 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1491 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    36 17 31 34 1 26 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1510 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 36 22 34 1 31 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2094 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1276 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 36 17 22 72 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2113 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) )) scalar056_07)

theorem coefficient_1252_1252 :
    rowColumnCheck integerGrams directData pair1252 1252 = true :=
  row_decoded_column integerGrams directData pair1252 pair1252 1252 pair_query1252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1252 pair1252 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1252
    pair1252 22 31 22 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1252.permutations pair_query1252.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1252 pair1252 1252 1252 106 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1252 pair_query1252 holo_map106
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 31 31 0 0 22 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1505 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 31
    22 31 106 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1505 ordered_query1505 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 22 31 22 106 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2099
    ordered_query2099 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 22 22 0 0 31 22 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2099 (by decide +kernel) )) scalar056_13)

theorem coefficient_1253_0160 :
    rowColumnCheck integerGrams directData pair1253 160 = true :=
  row_decoded_column integerGrams directData pair1253 pair0160 160 pair_query0160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair0160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1253 pair0160 22 32 2 29 0 0 0 0 0 pair_query1253.permutations pair_query0160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1253 pair0160 1253 160 234 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1253 pair_query0160 holo_map234 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    2 29 32 202 3 11 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1476 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 2 32 32 1 36 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1442 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 29 22 32 1 12 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2146 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0506 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 2 22 202 3 16 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2173 ordered_query0156 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1253_0409 :
    rowColumnCheck integerGrams directData pair1253 409 = true :=
  row_decoded_column integerGrams directData pair1253 pair0409 409 pair_query0409.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair0409 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1253
    pair0409 22 32 6 28 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1253.permutations pair_query0409.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1253 pair0409 1253 409 234 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1253 pair_query0409
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 28 32 206 3 13 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1480 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    28 6 32 36 2 27 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1502 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 28 22 36 2 12 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2150 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 28 6 22 206 3 16 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2172 ordered_query0424 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_05)

theorem coefficient_1253_0642 :
    rowColumnCheck integerGrams directData pair1253 642 = true :=
  row_decoded_column integerGrams directData pair1253 pair0642 642 pair_query0642.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair0642 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1253 pair0642 22 32 10 27 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1253.permutations
    pair_query0642.permutations (row_hnum_of_cached_queries integerGrams directData pair1253 pair0642 1253 642 234 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1253
    pair_query0642 holo_map234 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 27 32 142 3 13 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1484 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    27 10 32 100 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1501 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 27 22 100 2 12 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2154 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 27 10 22 142 3 16 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2171 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_1253_0751 :
    rowColumnCheck integerGrams directData pair1253 751 = true :=
  row_decoded_column integerGrams directData pair1253 pair0751 751 pair_query0751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair0751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1253 pair0751 22 32 12 25 0 0 0 0 0 pair_query1253.permutations pair_query0751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1253 pair0751 1253 751 234 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1253 pair_query0751 holo_map234 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 25 32 2 1 16 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0662 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 25 12 32 232 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1499 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 25 22 232 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2156 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 12 22 2 1 32 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2169 ordered_query0826
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1286 (by decide +kernel) )) scalar065_10)

theorem coefficient_1253_0806 :
    rowColumnCheck integerGrams directData pair1253 806 = true :=
  row_decoded_column integerGrams directData pair1253 pair0806 806 pair_query0806.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair0806 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1253
    pair0806 22 32 13 26 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1253.permutations pair_query0806.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1253 pair0806 1253 806 234 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1253 pair_query0806
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 26 32 10 2 13 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1487 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    26 13 32 224 3 17 4 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1500 ordered_query0903 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 13 26 22 224 3 9 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2157
    ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 13 22 10 2 26 4 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2170 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1253_0856 :
    rowColumnCheck integerGrams directData pair1253 856 = true :=
  row_decoded_column integerGrams directData pair1253 pair0856 856 pair_query0856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair0856 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1253 pair0856 22 32 14 23 0 0 0 0 0 pair_query1253.permutations pair_query0856.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1253 pair0856 1253 856 234 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1253 pair_query0856 holo_map234 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    14 23 32 138 2 13 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1488 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 23 14 32 96 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 23 22 96 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2158 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 14 22 138 2 25 4 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2167 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )) scalar065_10)

theorem coefficient_1253_0909 :
    rowColumnCheck integerGrams directData pair1253 909 = true :=
  row_decoded_column integerGrams directData pair1253 pair0909 909 pair_query0909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair0909 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1253 pair0909 22 32 15 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1253.permutations
    pair_query0909.permutations (row_hnum_of_cached_queries integerGrams directData pair1253 pair0909 1253 909 234 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1253
    pair_query0909 holo_map234 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 24 32 130 2 13 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1489 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    24 15 32 104 3 17 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1498 ordered_query1037 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 15 24 22 104 3 9 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2159
    ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 24 15 22 130 2 26 4 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2168 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1253_1071 :
    rowColumnCheck integerGrams directData pair1253 1071 = true :=
  row_decoded_column integerGrams directData pair1253 pair1071 1071 pair_query1071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair1071 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1253
    pair1071 22 32 18 36 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1253.permutations pair_query1071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1253 pair1071 1253 1071 234 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1253 pair_query1071
    holo_map234 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 36 32 200 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1492 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    36 18 32 34 1 26 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1510 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 36 22 34 1 32 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2162 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1316 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 36 18 22 200 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2180 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) )) scalar056_07)

theorem coefficient_1253_1253 :
    rowColumnCheck integerGrams directData pair1253 1253 = true :=
  row_decoded_column integerGrams directData pair1253 pair1253 1253 pair_query1253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1253 pair1253 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1253
    pair1253 22 32 22 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1253.permutations pair_query1253.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1253 pair1253 1253 1253 234 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1253 pair_query1253 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 32 32 0 0 22 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1506 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 32
    22 32 234 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1506 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 32 22 234 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2166
    ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 22 22 0 0 32 22 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2166 (by decide +kernel) )) scalar056_13)

theorem coefficient_1254_0224 :
    rowColumnCheck integerGrams directData pair1254 224 = true :=
  row_decoded_column integerGrams directData pair1254 pair0224 224 pair_query0224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair0224 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1254 pair0224 22 33 3 29 0 0 0 0 0 pair_query1254.permutations pair_query0224.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1254 pair0224 1254 224 226 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1254 pair_query0224 holo_map226 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    3 29 33 194 3 11 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1477 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 3 33 32 1 36 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1443 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 29 22 32 1 13 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 3 22 194 3 16 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2240 ordered_query0223 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0288 (by decide +kernel) )) scalar065_10)

theorem coefficient_1254_0469 :
    rowColumnCheck integerGrams directData pair1254 469 = true :=
  row_decoded_column integerGrams directData pair1254 pair0469 469 pair_query0469.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair0469 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1254
    pair0469 22 33 7 28 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1254.permutations pair_query0469.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1254 pair0469 1254 469 226 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1254 pair_query0469
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 28 33 198 3 13 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1481 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    28 7 33 36 2 27 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1502 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 28 22 36 2 13 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2218 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 28 7 22 198 3 16 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2239 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_05)

theorem coefficient_1254_0698 :
    rowColumnCheck integerGrams directData pair1254 698 = true :=
  row_decoded_column integerGrams directData pair1254 pair0698 698 pair_query0698.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair0698 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1254 pair0698 22 33 11 27 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1254.permutations
    pair_query0698.permutations (row_hnum_of_cached_queries integerGrams directData pair1254 pair0698 1254 698 226 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1254
    pair_query0698 holo_map226 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 27 33 134 3 13 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1485 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    27 11 33 100 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1501 ordered_query0770 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0760 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 27 22 100 2 13 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2222 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 27 11 22 134 3 16 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2238 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) )) scalar056_01)

theorem coefficient_1254_0752 :
    rowColumnCheck integerGrams directData pair1254 752 = true :=
  row_decoded_column integerGrams directData pair1254 pair0752 752 pair_query0752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair0752 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1254 pair0752 22 33 12 26 0 0 0 0 0 pair_query1254.permutations pair_query0752.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1254 pair0752 1254 752 226 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1254 pair_query0752 holo_map226 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 26 33 2 1 16 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0663 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 26 12 33 224 3 17 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1500 ordered_query0837 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 12 26 22 224 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2223 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 12 22 2 1 33 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2237 ordered_query0826
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1326 (by decide +kernel) )) scalar065_10)

theorem coefficient_1254_0805 :
    rowColumnCheck integerGrams directData pair1254 805 = true :=
  row_decoded_column integerGrams directData pair1254 pair0805 805 pair_query0805.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair0805 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1254 pair0805 22 33 13 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1254.permutations
    pair_query0805.permutations (row_hnum_of_cached_queries integerGrams directData pair1254 pair0805 1254 805 226 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1254
    pair_query0805 holo_map226 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 25 33 10 2 13 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1487 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    25 13 33 232 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1499 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 25 22 232 3 10 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2224 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    25 13 22 10 2 27 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2236 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0760 (by decide +kernel) )) scalar056_02)

theorem coefficient_1254_0857 :
    rowColumnCheck integerGrams directData pair1254 857 = true :=
  row_decoded_column integerGrams directData pair1254 pair0857 857 pair_query0857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair0857 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1254
    pair0857 22 33 14 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1254.permutations pair_query0857.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1254 pair0857 1254 857 226 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1254 pair_query0857
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 14 24 33 138 2 13 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1488 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0386 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    24 14 33 104 3 17 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1498 ordered_query0971 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 14 24 22 104 3 10 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2225
    ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 14 22 138 2 27 4 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2235 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0760
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1254_0908 :
    rowColumnCheck integerGrams directData pair1254 908 = true :=
  row_decoded_column integerGrams directData pair1254 pair0908 908 pair_query0908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair0908 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1254 pair0908 22 33 15 23 0 0 0 0 0 pair_query1254.permutations pair_query0908.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1254 pair0908 1254 908 226 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1254 pair_query0908 holo_map226 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    15 23 33 130 2 13 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1489 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 23 15 33 96 2 25 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 23 22 96 2 13 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2226 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 23 15 22 130 2 25 4 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2234 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )) scalar065_10)

theorem coefficient_1254_1119 :
    rowColumnCheck integerGrams directData pair1254 1119 = true :=
  row_decoded_column integerGrams directData pair1254 pair1119 1119 pair_query1119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair1119 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1254
    pair1119 22 33 19 36 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1254.permutations pair_query1119.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1254 pair1119 1254 1119 226 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1254 pair_query1119
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 36 33 192 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query1493 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    36 19 33 34 1 26 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1510 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 36 22 34 1 33 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2230 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1356 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 36 19 22 192 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2247 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) )) scalar056_07)

theorem coefficient_1254_1254 :
    rowColumnCheck integerGrams directData pair1254 1254 = true :=
  row_decoded_column integerGrams directData pair1254 pair1254 1254 pair_query1254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1254 pair1254 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1254
    pair1254 22 33 22 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1254.permutations pair_query1254.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1254 pair1254 1254 1254 226 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1254 pair_query1254 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 33 33 0 0 22 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1507 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 33
    22 33 226 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1507 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 33 22 226 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2233
    ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 22 22 0 0 33 22 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2233 (by decide +kernel) )) scalar056_13)

theorem coefficient_1255_0028 :
    rowColumnCheck integerGrams directData pair1255 28 = true :=
  row_decoded_column integerGrams directData pair1255 pair0028 28 pair_query0028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0028 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1255 pair0028 22 34 0 28 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1255.permutations
    pair_query0028.permutations (row_hnum_of_cached_queries integerGrams directData pair1255 pair0028 1255 28 102 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1255
    pair_query0028 holo_map102 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 28 34 66 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1474 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    28 0 34 36 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1502 ordered_query0034 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 28 22 36 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2278 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 28 0 22 66 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2306 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) )) scalar056_10)

theorem coefficient_1255_0287 :
    rowColumnCheck integerGrams directData pair1255 287 = true :=
  row_decoded_column integerGrams directData pair1255 pair0287 287 pair_query0287.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0287 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255 pair0287 22 34 4 29 0 0 0 0 0 pair_query1255.permutations pair_query0287.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1255 pair0287 1255 287 102 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0287 holo_map102 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 4 29 34 70 2 19 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 4 34 32 1 36 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 29 22 32 1 14 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2282 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 4 22 70 2 26 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2307 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_1255_0523 :
    rowColumnCheck integerGrams directData pair1255 523 = true :=
  row_decoded_column integerGrams directData pair1255 pair0523 523 pair_query0523.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0523 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255
    pair0523 22 34 8 23 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1255.permutations pair_query0523.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1255 pair0523 1255 523 102 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0523 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8 23 34 6 2 19 20 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1482 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 23 8 34 96 2 25 8 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1497 ordered_query0570 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 23 22 96 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2286
    ordered_query1563 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 8 22 6 2 25 8 28 1
    1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2301 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1255_0582 :
    rowColumnCheck integerGrams directData pair1255 582 = true :=
  row_decoded_column integerGrams directData pair1255 pair0582 582 pair_query0582.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0582 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255
    pair0582 22 34 9 24 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1255.permutations pair_query0582.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1255 pair0582 1255 582 102 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0582 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 9 24 34 14 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1483 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 24 9 34 104 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1498 ordered_query0637 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 9 24 22 104 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2287 ordered_query1630
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 24 9 22 14 3 17 5 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2302 ordered_query0625 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_1255_0640 :
    rowColumnCheck integerGrams directData pair1255 640 = true :=
  row_decoded_column integerGrams directData pair1255 pair0640 640 pair_query0640.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0640 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255
    pair0640 22 34 10 25 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1255.permutations pair_query0640.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1255 pair0640 1255 640 102 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0640 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 25 34 142 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1484 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 25 10 34 232 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1499 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 25 22 232 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2288 ordered_query1697
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 10 22 142 3 17 5 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2303 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_1255_0697 :
    rowColumnCheck integerGrams directData pair1255 697 = true :=
  row_decoded_column integerGrams directData pair1255 pair0697 697 pair_query0697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0697 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255
    pair0697 22 34 11 26 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1255.permutations pair_query0697.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1255 pair0697 1255 697 102 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0697 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 26 34 134 3 13 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1485 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 26 11 34 224 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1500 ordered_query0771 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 11 26 22 224 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2289 ordered_query1764
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 26 11 22 134 3 17 5 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2304 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_1255_0753 :
    rowColumnCheck integerGrams directData pair1255 753 = true :=
  row_decoded_column integerGrams directData pair1255 pair0753 753 pair_query0753.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0753 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255 pair0753 22 34 12 27 0 0 0 0 0 pair_query1255.permutations pair_query0753.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1255 pair0753 1255 753 102 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0753 holo_map102 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 12 27 34 2 1 16 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0664 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 27 12 34 100 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1501 ordered_query0838 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 27 22 100 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2290 ordered_query1831
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 12 22 2 1 34 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2305 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1366 (by decide +kernel) )) scalar065_10)

theorem coefficient_1255_0971 :
    rowColumnCheck integerGrams directData pair1255 971 = true :=
  row_decoded_column integerGrams directData pair1255 pair0971 971 pair_query0971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair0971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255 pair0971 22 34 16 35 0 0 0 0 0 pair_query1255.permutations pair_query0971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1255 pair0971 1255 971 102 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query0971 holo_map102 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 16 35 34 64 1 14 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 35 16 34 38 2 23 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1509 ordered_query1106 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 35 22 38 2 25 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2294 ordered_query2367 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 16 22 64 1 36 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query2313 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1255_1166 :
    rowColumnCheck integerGrams directData pair1255 1166 = true :=
  row_decoded_column integerGrams directData pair1255 pair1166 1166 pair_query1166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair1166 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1255 pair1166 22 34 20 36 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1255.permutations
    pair_query1166.permutations (row_hnum_of_cached_queries integerGrams directData pair1255 pair1166 1255 1166 102 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1255
    pair_query1166 holo_map102 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 36 34 68 1 34 36 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1494 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1396 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 36 20 34 34 1 26 24 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1510 ordered_query1374
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20 36 22 34 1 34 36 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2298 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1396 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 20 22 68 1 26 24 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2314
    ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1064 (by decide +kernel) )) scalar056_11)

theorem coefficient_1255_1206 :
    rowColumnCheck integerGrams directData pair1255 1206 = true :=
  row_decoded_column integerGrams directData pair1255 pair1206 1206 pair_query1206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair1206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255 pair1206 22 34 21 30 0 0 0 0 0 pair_query1255.permutations pair_query1206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1255 pair1206 1255 1206 102 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query1206 holo_map102 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 21 30 34 4 1 34 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1366 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 30 21 34 98 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 30 22 98 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2299 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 21 22 4 1 16 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2308 ordered_query1429 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0664 (by decide +kernel) )) scalar065_10)

theorem coefficient_1255_1255 :
    rowColumnCheck integerGrams directData pair1255 1255 = true :=
  row_decoded_column integerGrams directData pair1255 pair1255 1255 pair_query1255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair1255 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255
    pair1255 22 34 22 34 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1255.permutations pair_query1255.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1255 pair1255 1255 1255 102 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query1255 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 34 34 0 0 22 34 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1508 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 34
    22 34 102 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1508 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 22 34 22 102 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2300
    ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 22 22 0 0 34 22 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2312 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2300 (by decide +kernel) )) scalar056_15)

theorem coefficient_1255_1956 :
    rowColumnCheck integerGrams directData pair1255 1956 = true :=
  row_decoded_column integerGrams directData pair1255 pair1956 1956 pair_query1956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair1956 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255
    pair1956 22 34 42 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1255.permutations pair_query1956.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1255 pair1956 1255 1956 102 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query1956 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 42 45 34 7 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1516 ordered_query3049 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 45 42 34 97 3 6 9 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1519 ordered_query2848 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 42 45 22 97 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2320
    ordered_query3037 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 45 42 22 7 3 6 9 18 1
    1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2323 ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1255_2161 :
    rowColumnCheck integerGrams directData pair1255 2161 = true :=
  row_decoded_column integerGrams directData pair1255 pair2161 2161 pair_query2161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair2161 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255
    pair2161 22 34 52 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1255.permutations pair_query2161.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1255 pair2161 1255 2161 102 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query2161 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 52 55 34 23 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1526 ordered_query3719 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 55 52 34 113 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1529 ordered_query3518 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 52 55 22 113 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2330
    ordered_query3707 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 55 52 22 23 3 6 9 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2333 ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1255_2266 :
    rowColumnCheck integerGrams directData pair1255 2266 = true :=
  row_decoded_column integerGrams directData pair1255 pair2266 2266 pair_query2266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1255 pair2266 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1255
    pair2266 22 34 62 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1255.permutations pair_query2266.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1255 pair2266 1255 2266 102 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1255 pair_query2266 holo_map102
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 62 65 34 22 3 4 12 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1536 ordered_query4389 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 65
    62 34 112 3 6 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1539 ordered_query4188 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 62 65 22 112 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2340 ordered_query4377 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 65 62 22 22 3 6 9 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2343 ordered_query4176 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_01)

theorem coefficient_1256_0027 :
    rowColumnCheck integerGrams directData pair1256 27 = true :=
  row_decoded_column integerGrams directData pair1256 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0027 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1256
    pair0027 22 35 0 27 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1256.permutations pair_query0027.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1256 pair0027 1256 27 38 2 13 0 14 (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0027 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 27 35 66 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query1474 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27 0 35 100 2 27 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1501 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 27 22 100 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2345
    ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 0 22 66 2 26 0 28
    (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2372 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728
    (by decide +kernel) )) scalar056_04)

theorem coefficient_1256_0281 :
    rowColumnCheck integerGrams directData pair1256 281 = true :=
  row_decoded_column integerGrams directData pair1256 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0281 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1256 pair0281 22 35 4 23 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1256.permutations
    pair_query0281.permutations (row_hnum_of_cached_queries integerGrams directData pair1256 pair0281 1256 281 38 2 13 1 14 (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1256
    pair_query0281 holo_map038 holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 4 23 35 70 2 19 20 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1478 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    23 4 35 96 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1497 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 23 22 96 2 18 20 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2349 ordered_query1563 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 23 4 22 70 2 25 8 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2368 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0708 (by decide +kernel) )) scalar056_12)

theorem coefficient_1256_0344 :
    rowColumnCheck integerGrams directData pair1256 344 = true :=
  row_decoded_column integerGrams directData pair1256 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0344 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1256 pair0344 22 35 5 24 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1256.permutations
    pair_query0344.permutations (row_hnum_of_cached_queries integerGrams directData pair1256 pair0344 1256 344 38 2 13 2 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1256
    pair_query0344 holo_map038 holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 5 24 35 78 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1479 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    24 5 35 104 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1498 ordered_query0370 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 5 24 22 104 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2350 ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    24 5 22 78 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2369 ordered_query0357 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_1256_0406 :
    rowColumnCheck integerGrams directData pair1256 406 = true :=
  row_decoded_column integerGrams directData pair1256 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0406 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1256 pair0406 22 35 6 25 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1256.permutations
    pair_query0406.permutations (row_hnum_of_cached_queries integerGrams directData pair1256 pair0406 1256 406 38 2 13 3 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1256
    pair_query0406 holo_map038 holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 25 35 206 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1480 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    25 6 35 232 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1499 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 25 22 232 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2351 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    25 6 22 206 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2370 ordered_query0424 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_1256_0467 :
    rowColumnCheck integerGrams directData pair1256 467 = true :=
  row_decoded_column integerGrams directData pair1256 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0467 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1256 pair0467 22 35 7 26 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1256.permutations
    pair_query0467.permutations (row_hnum_of_cached_queries integerGrams directData pair1256 pair0467 1256 467 38 2 13 4 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1256
    pair_query0467 holo_map038 holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 26 35 198 3 13 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1481 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    26 7 35 224 3 17 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1500 ordered_query0504 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 7 26 22 224 3 12 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2352 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    26 7 22 198 3 17 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2371 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0311 (by decide +kernel) )) scalar063_02)

theorem coefficient_1256_0529 :
    rowColumnCheck integerGrams directData pair1256 529 = true :=
  row_decoded_column integerGrams directData pair1256 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0529 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1256 pair0529 22 35 8 29 0 0 0 0 0 pair_query1256.permutations pair_query0529.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1256 pair0529 1256 529 38 2 13 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0529 holo_map038 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    8 29 35 6 2 19 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 29 8 35 32 1 36 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 29 22 32 1 15 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0626 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 8 22 6 2 26 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2374 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_1256_0754 :
    rowColumnCheck integerGrams directData pair1256 754 = true :=
  row_decoded_column integerGrams directData pair1256 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0754 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1256 pair0754 22 35 12 28 0 0 0 0 0 pair_query1256.permutations pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1256 pair0754 1256 754 38 2 13 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 28 35 2 1 16 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0665 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 28 12 35 36 2 27 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1502 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 28 22 36 2 18 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query1898
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 12 22 2 1 35 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2373 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1406 (by decide +kernel) )) scalar065_10)

theorem coefficient_1256_0970 :
    rowColumnCheck integerGrams directData pair1256 970 = true :=
  row_decoded_column integerGrams directData pair1256 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair0970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1256 pair0970 22 35 16 34 0 0 0 0 0 pair_query1256.permutations pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1256 pair0970 1256 970 38 2 13 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1256 pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 22 16 34 35 64 1 14 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0596 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 34 16 35 102 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1508 ordered_query1107 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 34 22 102 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2361 ordered_query2300 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 16 22 64 1 26 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query2379 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1044 (by decide +kernel) )) scalar065_10)

theorem coefficient_1256_1160 :
    rowColumnCheck integerGrams directData pair1256 1160 = true :=
  row_decoded_column integerGrams directData pair1256 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair1160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1256 pair1160 22 35 20 30 0 0 0 0 0 pair_query1256.permutations pair_query1160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1256 pair1160 1256 1160 38 2 13 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1256 pair_query1160 holo_map038 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 22 20 30 35 68 1 34 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1366 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 30 20 35 98 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 30 22 98 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2365 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 20 22 68 1 16 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query1362
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0664 (by decide +kernel) )) scalar065_10)

theorem coefficient_1256_1212 :
    rowColumnCheck integerGrams directData pair1256 1212 = true :=
  row_decoded_column integerGrams directData pair1256 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair1212 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1256 pair1212 22 35 21 36 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1256.permutations
    pair_query1212.permutations (row_hnum_of_cached_queries integerGrams directData pair1256 pair1212 1256 1212 38 2 13 12 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query1256 pair_query1212 holo_map038 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 36 35 4 1 34 36 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1495 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1396 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 36 21 35 34 1 26 25 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1510 ordered_query1442
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 36 22 34 1 35 36 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2366 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 21 22 4 1 26 24 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2381
    ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1064 (by decide +kernel) )) scalar056_11)

theorem coefficient_1256_1256 :
    rowColumnCheck integerGrams directData pair1256 1256 = true :=
  row_decoded_column integerGrams directData pair1256 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair1256 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1256
    pair1256 22 35 22 35 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1256.permutations pair_query1256.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1256 pair1256 1256 1256 38 2 13 13 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1256 pair_query1256 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 35 35 0 0 22 35 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1509 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 35
    22 35 38 2 23 23 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1509 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 35 22 38 2 26 26 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2367
    ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 22 22 0 0 35 22 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2380 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2367 (by decide +kernel) )) scalar056_15)

theorem coefficient_1256_1931 :
    rowColumnCheck integerGrams directData pair1256 1931 = true :=
  row_decoded_column integerGrams directData pair1256 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair1931 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1256 pair1931 22 35 41 45 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1256.permutations
    pair_query1931.permutations (row_hnum_of_cached_queries integerGrams directData pair1256 pair1931 1256 1931 38 2 13 5 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1256
    pair_query1931 holo_map038 holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 41 45 35 71 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1515 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    45 41 35 97 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1519 ordered_query2782 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 41 45 22 97 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2386 ordered_query3037 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 45 41 22 71 3 6 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2390 ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1256_2146 :
    rowColumnCheck integerGrams directData pair1256 2146 = true :=
  row_decoded_column integerGrams directData pair1256 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair2146 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1256 pair2146 22 35 51 55 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1256.permutations
    pair_query2146.permutations (row_hnum_of_cached_queries integerGrams directData pair1256 pair2146 1256 2146 38 2 13 6 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1256
    pair_query2146 holo_map038 holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 51 55 35 87 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1525 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    55 51 35 113 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1529 ordered_query3452 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 51 55 22 113 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2396 ordered_query3707 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 55 51 22 87 3 6 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2400 ordered_query3439 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1256_2261 :
    rowColumnCheck integerGrams directData pair1256 2261 = true :=
  row_decoded_column integerGrams directData pair1256 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1256 pair2261 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1256 pair2261 22 35 61 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1256.permutations
    pair_query2261.permutations (row_hnum_of_cached_queries integerGrams directData pair1256 pair2261 1256 2261 38 2 13 7 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1256
    pair_query2261 holo_map038 holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 61 65 35 86 3 4 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1535 ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 65 61 35 112 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1539 ordered_query4122 First066Data.first066_mixed_map112
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 61 65 22 112 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2406 ordered_query4377 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 65 61 22 86 3 6 9 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2410 ordered_query4109
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) )) scalar063_02)

theorem coefficient_1257_0023 :
    rowColumnCheck integerGrams directData pair1257 23 = true :=
  row_decoded_column integerGrams directData pair1257 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair0023 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair0023 22 36 0 23 0 0 0 0 0 pair_query1257.permutations pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair0023 1257 23 34 1 16 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    0 23 36 66 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1474 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 23 0 36 96 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 23 22 96 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2412 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 0 22 66 2 25 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2435 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_0090 :
    rowColumnCheck integerGrams directData pair1257 90 = true :=
  row_decoded_column integerGrams directData pair1257 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair0090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair0090 22 36 1 24 0 0 0 0 0 pair_query1257.permutations pair_query0090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair0090 1257 90 34 1 16 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query0090 holo_map034 holo_dim1 holo_nums1 entry_holo1_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    1 24 36 74 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1475 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 24 1 36 104 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1498 ordered_query0103 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 1 24 22 104 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2413 ordered_query1630 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 1 22 74 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2436 ordered_query0089 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_0156 :
    rowColumnCheck integerGrams directData pair1257 156 = true :=
  row_decoded_column integerGrams directData pair1257 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair0156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair0156 22 36 2 25 0 0 0 0 0 pair_query1257.permutations pair_query0156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair0156 1257 156 34 1 16 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query0156 holo_map034 holo_dim1 holo_nums1 entry_holo1_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    2 25 36 202 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1476 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 25 2 36 232 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1499 ordered_query0170 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 2 25 22 232 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2414 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 2 22 202 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2437 ordered_query0156 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_0221 :
    rowColumnCheck integerGrams directData pair1257 221 = true :=
  row_decoded_column integerGrams directData pair1257 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair0221 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair0221 22 36 3 26 0 0 0 0 0 pair_query1257.permutations pair_query0221.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair0221 1257 221 34 1 16 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query0221 holo_map034 holo_dim1 holo_nums1 entry_holo1_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    3 26 36 194 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1477 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 26 3 36 224 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1500 ordered_query0237 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 3 26 22 224 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2415 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 3 22 194 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2438 ordered_query0223 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1257_0285 :
    rowColumnCheck integerGrams directData pair1257 285 = true :=
  row_decoded_column integerGrams directData pair1257 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1257 pair0285 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1257 pair0285 22 36 4 27 0 0 0 0 0 pair_query1257.permutations pair_query0285.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1257 pair0285 1257 285 34 1 16 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1257 pair_query0285 holo_map034 holo_dim1 holo_nums1 entry_holo1_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    4 27 36 70 2 19 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 27 4 36 100 2 27 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1501 ordered_query0304 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 27 22 100 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2416 ordered_query1831
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 27 4 22 70 2 27 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2439 ordered_query0290 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
