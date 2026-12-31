/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch002.coefficient_1060_0163
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1060_0163 :
    rowColumnCheck integerGrams directData pair1060 163 = true :=
  row_decoded_column integerGrams directData pair1060 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair0163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060 pair0163 18 25 2 32 0 0 0 0 0 pair_query1060.permutations pair_query0163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1060 pair0163 1060 163 32 1 12 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query0163 holo_map032 holo_dim1 holo_nums1 entry_holo1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 32 25 2 1 12 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0512 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 32 2 25 34 1 22 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1238 ordered_query0159 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0882 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 32 18 34 1 12 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1677 ordered_query2162
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 2 18 2 1 22 2 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1707 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0882 (by decide +kernel) )) scalar065_10)

theorem coefficient_1060_0228 :
    rowColumnCheck integerGrams directData pair1060 228 = true :=
  row_decoded_column integerGrams directData pair1060 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair0228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060 pair0228 18 25 3 33 0 0 0 0 0 pair_query1060.permutations pair_query0228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1060 pair0228 1060 228 32 1 12 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query0228 holo_map032 holo_dim1 holo_nums1 entry_holo1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    3 33 25 10 2 18 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1209 ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 33 3 25 42 2 22 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1239 ordered_query0226 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 3 33 18 42 2 18 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1678 ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 33 3 18 10 2 22 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1708 ordered_query0219 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) )) scalar065_10)

theorem coefficient_1060_0292 :
    rowColumnCheck integerGrams directData pair1060 292 = true :=
  row_decoded_column integerGrams directData pair1060 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair0292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060 pair0292 18 25 4 34 0 0 0 0 0 pair_query1060.permutations pair_query0292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1060 pair0292 1060 292 32 1 12 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query0292 holo_map032 holo_dim1 holo_nums1 entry_holo1_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    4 34 25 142 3 8 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1210 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 34 4 25 174 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1240 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 4 34 18 174 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1679 ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 4 18 142 3 14 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1709 ordered_query0286 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) )) scalar065_10)

theorem coefficient_1060_0535 :
    rowColumnCheck integerGrams directData pair1060 535 = true :=
  row_decoded_column integerGrams directData pair1060 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair0535 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060 pair0535 18 25 8 35 0 0 0 0 0 pair_query1060.permutations pair_query0535.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1060 pair0535 1060 535 32 1 12 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query0535 holo_map032 holo_dim1 holo_nums1 entry_holo1_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    8 35 25 206 3 8 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1214 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 35 8 25 238 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1241 ordered_query0561 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 8 35 18 238 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1683 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 8 18 206 3 14 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1710 ordered_query0554 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) )) scalar065_10)

theorem coefficient_1060_0762 :
    rowColumnCheck integerGrams directData pair1060 762 = true :=
  row_decoded_column integerGrams directData pair1060 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair0762 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060 pair0762 18 25 12 36 0 0 0 0 0 pair_query1060.permutations pair_query0762.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1060 pair0762 1060 762 32 1 12 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query0762 holo_map032 holo_dim1 holo_nums1 entry_holo1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    12 36 25 202 3 8 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1218 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 36 12 25 234 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1242 ordered_query0829 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 12 36 18 234 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1687 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 12 18 202 3 14 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1711 ordered_query0822 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) )) scalar065_10)

theorem coefficient_1060_0959 :
    rowColumnCheck integerGrams directData pair1060 959 = true :=
  row_decoded_column integerGrams directData pair1060 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair0959 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair0959 18 25 16 23 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1060.permutations
    pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair0959 1060 959 32 1 12 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1060 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 23 25 136 1 14 5 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1222 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 23 16 25 168 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1229 ordered_query1097
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 16 23 18 168 2 21 20 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1691 ordered_query1559 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 16 18 136 1 15 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1698
    ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0604 (by decide +kernel) )) scalar065_11)

theorem coefficient_1060_1010 :
    rowColumnCheck integerGrams directData pair1060 1010 = true :=
  row_decoded_column integerGrams directData pair1060 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair1010 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair1010 18 25 17 24 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1060.permutations
    pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair1010 1060 1010 32 1 12 11 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1060
    pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 24 25 128 1 24 35 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1223 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0995 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    24 17 25 160 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1230 ordered_query1164 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 17 24 18 160 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1692 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 24 17 18 128 1 25 34 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1699 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1034 (by decide +kernel) )) scalar065_13)

theorem coefficient_1060_1060 :
    rowColumnCheck integerGrams directData pair1060 1060 = true :=
  row_decoded_column integerGrams directData pair1060 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair1060 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060
    pair1060 18 25 18 25 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1060.permutations pair_query1060.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1060 pair1060 1060 1060 32 1 12 12 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query1060 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 25 25 0 0 18 25 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25
    18 25 32 1 32 32 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1231 ordered_query1231 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 25 18 32 1 22 22 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query1693 ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0902 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 25 18 18 0 0 25 18 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1700 ordered_query1224 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1693 (by decide +kernel) )) scalar065_14)

theorem coefficient_1060_1109 :
    rowColumnCheck integerGrams directData pair1060 1109 = true :=
  row_decoded_column integerGrams directData pair1060 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair1109 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair1109 18 25 19 26 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1060.permutations
    pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair1109 1060 1109 32 1 12 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1060
    pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 26 25 8 1 24 35 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1225 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0995 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    26 19 25 40 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1232 ordered_query1298 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 19 26 18 40 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1694 ordered_query1760 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 26 19 18 8 1 25 34 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1701 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1034 (by decide +kernel) )) scalar065_13)

theorem coefficient_1060_1157 :
    rowColumnCheck integerGrams directData pair1060 1157 = true :=
  row_decoded_column integerGrams directData pair1060 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair1157 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair1157 18 25 20 27 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1060.permutations
    pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair1157 1060 1157 32 1 12 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1060 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 27 25 140 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1226 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 27 20 25 172 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1233 ordered_query1365 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 27 18 172 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1695 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 27 20 18 140 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1702 ordered_query1358 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1060_1204 :
    rowColumnCheck integerGrams directData pair1060 1204 = true :=
  row_decoded_column integerGrams directData pair1060 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair1204 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair1204 18 25 21 28 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1060.permutations
    pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair1204 1060 1204 32 1 12 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1060 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 28 25 204 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1227 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 28 21 25 236 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1234 ordered_query1432 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 21 28 18 236 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1696 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 28 21 18 204 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1703 ordered_query1425 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1060_1250 :
    rowColumnCheck integerGrams directData pair1060 1250 = true :=
  row_decoded_column integerGrams directData pair1060 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair1250 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair1250 18 25 22 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1060.permutations
    pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair1250 1060 1250 32 1 12 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1060 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 29 25 200 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1228 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 29 22 25 232 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1235 ordered_query1499 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 22 29 18 232 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1697 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 29 22 18 200 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1704 ordered_query1492 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1060_1822 :
    rowColumnCheck integerGrams directData pair1060 1822 = true :=
  row_decoded_column integerGrams directData pair1060 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair1822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060 pair1822 18 25 37 46 0 0 0 0 0 pair_query1060.permutations pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1060 pair1822 1060 1822 32 1 12 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 37 46 25 139 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1243 ordered_query3107 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 46 37 25 171 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1252 ordered_query2504 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 37 46 18 171 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1712 ordered_query3100 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 46 37 18 139 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1721 ordered_query2497 mixed_map139
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1060_2003 :
    rowColumnCheck integerGrams directData pair1060 2003 = true :=
  row_decoded_column integerGrams directData pair1060 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair2003 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair2003 18 25 44 45 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1060.permutations
    pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair2003 1060 2003 32 1 12 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1060 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 44 45 25 137 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1250 ordered_query3040 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 45 44 25 169 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1251 ordered_query2973
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 44 45 18 169 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1719 ordered_query3033 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 45 44 18 137 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1720
    ordered_query2966 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1060_2077 :
    rowColumnCheck integerGrams directData pair1060 2077 = true :=
  row_decoded_column integerGrams directData pair1060 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair2077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060 pair2077 18 25 47 56 0 0 0 0 0 pair_query1060.permutations pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1060 pair2077 1060 2077 32 1 12 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 47 56 25 155 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1253 ordered_query3777 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 56 47 25 187 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1262 ordered_query3174 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 47 56 18 187 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1722 ordered_query3770 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 56 47 18 155 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1731 ordered_query3167 mixed_map155
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1060_2188 :
    rowColumnCheck integerGrams directData pair1060 2188 = true :=
  row_decoded_column integerGrams directData pair1060 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair2188 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair2188 18 25 54 55 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1060.permutations
    pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair2188 1060 2188 32 1 12 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1060 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 54 55 25 153 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1260 ordered_query3710 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 55 54 25 185 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1261 ordered_query3643
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 54 55 18 185 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1729 ordered_query3703 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 55 54 18 153 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1730
    ordered_query3636 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1060_2232 :
    rowColumnCheck integerGrams directData pair1060 2232 = true :=
  row_decoded_column integerGrams directData pair1060 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair2232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1060 pair2232 18 25 57 66 0 0 0 0 0 pair_query1060.permutations pair_query2232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1060 pair2232 1060 2232 32 1 12 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1060 pair_query2232 holo_map032 holo_dim1 holo_nums1 entry_holo1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 57 66 25 154 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1263 ordered_query4447 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 66 57 25 186 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1272 ordered_query3844 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 57 66 18 186 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1732 ordered_query4440
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 66 57 18 154 3 5 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1741 ordered_query3837 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1060_2273 :
    rowColumnCheck integerGrams directData pair1060 2273 = true :=
  row_decoded_column integerGrams directData pair1060 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1060 pair2273 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1060 pair2273 18 25 64 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1060.permutations
    pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData pair1060 pair2273 1060 2273 32 1 12 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1060 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 64 65 25 152 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1270 ordered_query4380 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 65 64 25 184 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1271 ordered_query4313
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 64 65 18 184 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1739 ordered_query4373 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 65 64 18 152 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1740
    ordered_query4306 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1061_0031 :
    rowColumnCheck integerGrams directData pair1061 31 = true :=
  row_decoded_column integerGrams directData pair1061 pair0031 31 pair_query0031.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair0031 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1061
    pair0031 18 26 0 31 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1061.permutations pair_query0031.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1061 pair0031 1061 31 40 2 13 0 14 (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1061 pair_query0031 holo_map040
    holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 0 31 26 138 2 17 26 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query1206 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 31 0 26 162 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1237 ordered_query0026 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 0 31 18 162 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1742 ordered_query2095
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 31 0 18 138 2 23 0 28 (-1) 1 (-12875701554952160401888931520)
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1773 ordered_query0018 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644 (by decide +kernel) )) scalar056_04)

theorem coefficient_1061_0096 :
    rowColumnCheck integerGrams directData pair1061 96 = true :=
  row_decoded_column integerGrams directData pair1061 pair0096 96 pair_query0096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair0096 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1061 pair0096 18 26 1 30 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1061.permutations
    pair_query0096.permutations (row_hnum_of_cached_queries integerGrams directData pair1061 pair0096 1061 96 40 2 13 1 14 (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1061
    pair_query0096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 1 30 26 130 2 18 24 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1207 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    30 1 26 170 2 21 8 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1236 ordered_query0093 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 1 30 18 170 2 19 24 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1743 ordered_query2028 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    30 1 18 130 2 21 9 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1772 ordered_query0085 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) )) scalar056_12)

theorem coefficient_1061_0164 :
    rowColumnCheck integerGrams directData pair1061 164 = true :=
  row_decoded_column integerGrams directData pair1061 pair0164 164 pair_query0164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair0164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1061 pair0164 18 26 2 33 0 0 0 0 0 pair_query1061.permutations pair_query0164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1061 pair0164 1061 164 40 2 13 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1061 pair_query0164 holo_map040 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 33 26 2 1 12 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0513 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 33 2 26 42 2 22 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1239 ordered_query0160 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 2 33 18 42 2 19 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1744 ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 2 18 2 1 23 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1775 ordered_query0152
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0922 (by decide +kernel) )) scalar065_10)

theorem coefficient_1061_0227 :
    rowColumnCheck integerGrams directData pair1061 227 = true :=
  row_decoded_column integerGrams directData pair1061 pair0227 227 pair_query0227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair0227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1061 pair0227 18 26 3 32 0 0 0 0 0 pair_query1061.permutations pair_query0227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1061 pair0227 1061 227 40 2 13 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1061 pair_query0227 holo_map040 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    3 32 26 10 2 18 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1209 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 32 3 26 34 1 22 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1238 ordered_query0227 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0883 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 32 18 34 1 13 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1745 ordered_query2162
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 3 18 10 2 23 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1774 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) )) scalar065_10)

theorem coefficient_1061_0354 :
    rowColumnCheck integerGrams directData pair1061 354 = true :=
  row_decoded_column integerGrams directData pair1061 pair0354 354 pair_query0354.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair0354 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1061 pair0354 18 26 5 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1061.permutations
    pair_query0354.permutations (row_hnum_of_cached_queries integerGrams directData pair1061 pair0354 1061 354 40 2 13 2 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1061
    pair_query0354 holo_map040 holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 34 26 134 3 9 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1211 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    34 5 26 174 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1240 ordered_query0361 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 34 18 174 3 10 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1747 ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    34 5 18 134 3 14 4 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1776 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) )) scalar063_02)

theorem coefficient_1061_0593 :
    rowColumnCheck integerGrams directData pair1061 593 = true :=
  row_decoded_column integerGrams directData pair1061 pair0593 593 pair_query0593.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair0593 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1061 pair0593 18 26 9 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1061.permutations
    pair_query0593.permutations (row_hnum_of_cached_queries integerGrams directData pair1061 pair0593 1061 593 40 2 13 3 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1061
    pair_query0593 holo_map040 holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 35 26 198 3 9 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1215 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    35 9 26 238 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1241 ordered_query0629 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 9 35 18 238 3 10 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1751 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    35 9 18 198 3 14 4 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1777 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) )) scalar063_02)

theorem coefficient_1061_0816 :
    rowColumnCheck integerGrams directData pair1061 816 = true :=
  row_decoded_column integerGrams directData pair1061 pair0816 816 pair_query0816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair0816 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1061 pair0816 18 26 13 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1061.permutations
    pair_query0816.permutations (row_hnum_of_cached_queries integerGrams directData pair1061 pair0816 1061 816 40 2 13 4 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1061
    pair_query0816 holo_map040 holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 13 36 26 194 3 9 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1219 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    36 13 26 234 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1242 ordered_query0897 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 13 36 18 234 3 10 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1755 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    36 13 18 194 3 14 4 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1778 ordered_query0889 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) )) scalar063_02)

theorem coefficient_1061_0960 :
    rowColumnCheck integerGrams directData pair1061 960 = true :=
  row_decoded_column integerGrams directData pair1061 pair0960 960 pair_query0960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair0960 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1061 pair0960 18 26 16 24 0 0 0 0 0 pair_query1061.permutations pair_query0960.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1061 pair0960 1061 960 40 2 13 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1061 pair_query0960 holo_map040 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 18 16 24 26 136 1 14 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0585 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 24 16 26 160 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1230 ordered_query1098 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 16 24 18 160 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1758 ordered_query1626
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 16 18 136 1 35 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1766 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1404 (by decide +kernel) )) scalar065_10)

theorem coefficient_1061_1009 :
    rowColumnCheck integerGrams directData pair1061 1009 = true :=
  row_decoded_column integerGrams directData pair1061 pair1009 1009 pair_query1009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair1009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1061 pair1009 18 26 17 23 0 0 0 0 0 pair_query1061.permutations pair_query1009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1061 pair1009 1061 1009 40 2 13 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1061 pair_query1009 holo_map040 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 18 17 23 26 128 1 24 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0965 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 23 17 26 168 2 25 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1229 ordered_query1165 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 17 23 18 168 2 23 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1759 ordered_query1559
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 17 18 128 1 15 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1765 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_1061_1061 :
    rowColumnCheck integerGrams directData pair1061 1061 = true :=
  row_decoded_column integerGrams directData pair1061 pair1061 1061 pair_query1061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair1061 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1061
    pair1061 18 26 18 26 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1061.permutations pair_query1061.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1061 pair1061 1061 1061 40 2 13 13 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1061 pair_query1061 holo_map040
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 26 26 0 0 18 26 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 26
    18 26 40 2 26 26 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1232 ordered_query1232 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 18 26 18 40 2 23 23 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query1760 ordered_query1760 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 26 18 18 0 0 26 18 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1768 ordered_query1224 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1760 (by decide +kernel) )) scalar056_15)

theorem coefficient_1061_1108 :
    rowColumnCheck integerGrams directData pair1061 1108 = true :=
  row_decoded_column integerGrams directData pair1061 pair1108 1108 pair_query1108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair1108 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1061 pair1108 18 26 19 25 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1061.permutations
    pair_query1108.permutations (row_hnum_of_cached_queries integerGrams directData pair1061 pair1108 1061 1108 40 2 13 12 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query1061 pair_query1108 holo_map040 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 25 26 8 1 24 25 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1225 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0985 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 25 19 26 32 1 32 33 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1231 ordered_query1299
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 25 18 32 1 23 22 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1761 ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0942 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 19 18 8 1 35 34 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1767
    ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1434 (by decide +kernel) )) scalar056_11)

theorem coefficient_1061_1851 :
    rowColumnCheck integerGrams directData pair1061 1851 = true :=
  row_decoded_column integerGrams directData pair1061 pair1851 1851 pair_query1851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair1851 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1061 pair1851 18 26 38 46 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1061.permutations
    pair_query1851.permutations (row_hnum_of_cached_queries integerGrams directData pair1061 pair1851 1061 1851 40 2 13 5 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1061
    pair_query1851 holo_map040 holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 38 46 26 131 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1244 ordered_query3108 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    46 38 26 171 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1252 ordered_query2572 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 38 46 18 171 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1780 ordered_query3100 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    46 38 18 131 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1788 ordered_query2564 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_1061_2096 :
    rowColumnCheck integerGrams directData pair1061 2096 = true :=
  row_decoded_column integerGrams directData pair1061 pair2096 2096 pair_query2096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair2096 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1061 pair2096 18 26 48 56 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1061.permutations
    pair_query2096.permutations (row_hnum_of_cached_queries integerGrams directData pair1061 pair2096 1061 2096 40 2 13 6 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1061
    pair_query2096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 48 56 26 147 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1254 ordered_query3778 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    56 48 26 187 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1262 ordered_query3242 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 48 56 18 187 3 4 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1790 ordered_query3770 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    56 48 18 147 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1798 ordered_query3234 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_1061_2241 :
    rowColumnCheck integerGrams directData pair1061 2241 = true :=
  row_decoded_column integerGrams directData pair1061 pair2241 2241 pair_query2241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1061 pair2241 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1061 pair2241 18 26 58 66 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1061.permutations
    pair_query2241.permutations (row_hnum_of_cached_queries integerGrams directData pair1061 pair2241 1061 2241 40 2 13 7 14 (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1061
    pair_query2241 holo_map040 holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 58 66 26 146 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1264 ordered_query4448 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 18 66 58 26 186 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1272 ordered_query3912 First066Data.first066_mixed_map186
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 58 66 18 186 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1800 ordered_query4440 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 66 58 18 146 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1808 ordered_query3904
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_1062_0165 :
    rowColumnCheck integerGrams directData pair1062 165 = true :=
  row_decoded_column integerGrams directData pair1062 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair0165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1062 pair0165 18 27 2 34 0 0 0 0 0 pair_query1062.permutations pair_query0165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1062 pair0165 1062 165 172 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1062 pair_query0165 holo_map172 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 34 27 2 1 12 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0514 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 34 2 27 174 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1240 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2 34 18 174 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1811 ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 2 18 2 1 24 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1843 ordered_query0152
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0962 (by decide +kernel) )) scalar065_10)

theorem coefficient_1062_0290 :
    rowColumnCheck integerGrams directData pair1062 290 = true :=
  row_decoded_column integerGrams directData pair1062 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair0290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1062 pair0290 18 27 4 32 0 0 0 0 0 pair_query1062.permutations pair_query0290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1062 pair0290 1062 290 172 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1062 pair_query0290 holo_map172 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    4 32 27 142 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1210 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 32 4 27 34 1 22 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1238 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0884 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 32 18 34 1 14 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query2162
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 4 18 142 3 15 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1841 ordered_query0286 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1062_0353 :
    rowColumnCheck integerGrams directData pair1062 353 = true :=
  row_decoded_column integerGrams directData pair1062 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair0353 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1062
    pair0353 18 27 5 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1062.permutations pair_query0353.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1062 pair0353 1062 353 172 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1062 pair_query0353
    holo_map172 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 33 27 134 3 9 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1211 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    33 5 27 42 2 22 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1239 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 33 18 42 2 11 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1814
    ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 5 18 134 3 15 4 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1842 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1062_0411 :
    rowColumnCheck integerGrams directData pair1062 411 = true :=
  row_decoded_column integerGrams directData pair1062 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair0411 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1062 pair0411 18 27 6 30 0 0 0 0 0 pair_query1062.permutations pair_query0411.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1062 pair0411 1062 411 172 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1062 pair_query0411 holo_map172 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    6 30 27 6 2 12 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1212 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 30 6 27 170 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1236 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 30 18 170 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1815 ordered_query2028 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 6 18 6 2 21 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1839 ordered_query0420 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_1062_0472 :
    rowColumnCheck integerGrams directData pair1062 472 = true :=
  row_decoded_column integerGrams directData pair1062 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair0472 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1062 pair0472 18 27 7 31 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1062.permutations
    pair_query0472.permutations (row_hnum_of_cached_queries integerGrams directData pair1062 pair0472 1062 472 172 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1062
    pair_query0472 holo_map172 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 7 31 27 14 3 9 16 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1213 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    31 7 27 162 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1237 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 31 18 162 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1816
    ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31 7 18 14 3 15 4 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1840 ordered_query0487 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1062_0651 :
    rowColumnCheck integerGrams directData pair1062 651 = true :=
  row_decoded_column integerGrams directData pair1062 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair0651 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1062
    pair0651 18 27 10 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1062.permutations pair_query0651.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1062 pair0651 1062 651 172 3 8 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1062 pair_query0651 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 10 36 27 70 2 12 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1216 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 36 10 27 234 3 14 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1242 ordered_query0697 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 10 36 18 234 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1819 ordered_query2430
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 10 18 70 2 22 3 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1845 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619 (by decide +kernel) )) scalar056_06)

theorem coefficient_1062_0868 :
    rowColumnCheck integerGrams directData pair1062 868 = true :=
  row_decoded_column integerGrams directData pair1062 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair0868 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1062 pair0868 18 27 14 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1062.permutations
    pair_query0868.permutations (row_hnum_of_cached_queries integerGrams directData pair1062 pair0868 1062 868 172 3 8 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1062
    pair_query0868 holo_map172 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 14 35 27 66 2 12 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1220 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    35 14 27 238 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1241 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 35 18 238 3 12 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1823 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    35 14 18 66 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1844 ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) )) scalar056_02)

theorem coefficient_1062_1062 :
    rowColumnCheck integerGrams directData pair1062 1062 = true :=
  row_decoded_column integerGrams directData pair1062 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair1062 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1062
    pair1062 18 27 18 27 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1062.permutations pair_query1062.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1062 pair1062 1062 1062 172 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1062 pair_query1062 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 27 27 0 0 18 27 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 27
    18 27 172 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1233 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 27 18 172 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1827
    ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 18 18 0 0 27 18 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1836 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1827 (by decide +kernel) )) scalar056_13)

theorem coefficient_1062_1155 :
    rowColumnCheck integerGrams directData pair1062 1155 = true :=
  row_decoded_column integerGrams directData pair1062 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1062 pair1155 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1062
    pair1155 18 27 20 25 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1062.permutations pair_query1155.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1062 pair1155 1062 1155 172 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1062 pair_query1155
    holo_map172 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 25 27 140 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1226 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25 20 27 32 1 32 34 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1231 ordered_query1367 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 25 18 32 1 24 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1829
    ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0982 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 20 18 140 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1834 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1063_0166 :
    rowColumnCheck integerGrams directData pair1063 166 = true :=
  row_decoded_column integerGrams directData pair1063 pair0166 166 pair_query0166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair0166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1063 pair0166 18 28 2 35 0 0 0 0 0 pair_query1063.permutations pair_query0166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1063 pair0166 1063 166 236 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1063 pair_query0166 holo_map236 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 35 28 2 1 12 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 35 2 28 238 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1241 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 2 35 18 238 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1878 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 2 18 2 1 25 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query0152
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1002 (by decide +kernel) )) scalar065_10)

theorem coefficient_1063_0417 :
    rowColumnCheck integerGrams directData pair1063 417 = true :=
  row_decoded_column integerGrams directData pair1063 pair0417 417 pair_query0417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair0417 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1063 pair0417 18 28 6 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1063.permutations
    pair_query0417.permutations (row_hnum_of_cached_queries integerGrams directData pair1063 pair0417 1063 417 236 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1063
    pair_query0417 holo_map236 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 6 36 28 6 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1212 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    36 6 28 234 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1242 ordered_query0430 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 6 36 18 234 3 12 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1882 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    36 6 18 6 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1912 ordered_query0420 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) )) scalar056_02)

theorem coefficient_1063_0532 :
    rowColumnCheck integerGrams directData pair1063 532 = true :=
  row_decoded_column integerGrams directData pair1063 pair0532 532 pair_query0532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair0532 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1063 pair0532 18 28 8 32 0 0 0 0 0 pair_query1063.permutations pair_query0532.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1063 pair0532 1063 532 236 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1063 pair_query0532 holo_map236 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    8 32 28 206 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1214 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 32 8 28 34 1 22 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1238 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0885 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 32 18 34 1 15 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query2162
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 8 18 206 3 15 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1908 ordered_query0554 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1063_0591 :
    rowColumnCheck integerGrams directData pair1063 591 = true :=
  row_decoded_column integerGrams directData pair1063 pair0591 591 pair_query0591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair0591 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1063
    pair0591 18 28 9 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1063.permutations pair_query0591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1063 pair0591 1063 591 236 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1063 pair_query0591
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 33 28 198 3 9 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1215 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    33 9 28 42 2 22 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1239 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 33 18 42 2 12 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1885
    ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 9 18 198 3 15 4 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1909 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1063_0645 :
    rowColumnCheck integerGrams directData pair1063 645 = true :=
  row_decoded_column integerGrams directData pair1063 pair0645 645 pair_query0645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair0645 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1063 pair0645 18 28 10 30 0 0 0 0 0 pair_query1063.permutations pair_query0645.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1063 pair0645 1063 645 236 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1063 pair_query0645 holo_map236 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    10 30 28 70 2 12 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1216 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 30 10 28 170 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1236 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 30 18 170 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1886 ordered_query2028 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 10 18 70 2 21 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906
    ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_1063_0702 :
    rowColumnCheck integerGrams directData pair1063 702 = true :=
  row_decoded_column integerGrams directData pair1063 pair0702 702 pair_query0702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair0702 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1063 pair0702 18 28 11 31 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1063.permutations
    pair_query0702.permutations (row_hnum_of_cached_queries integerGrams directData pair1063 pair0702 1063 702 236 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1063
    pair_query0702 holo_map236 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 31 28 78 3 9 16 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1217 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    31 11 28 162 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1237 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 31 18 162 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1887
    ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31 11 18 78 3 15 4 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1907 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1063_0867 :
    rowColumnCheck integerGrams directData pair1063 867 = true :=
  row_decoded_column integerGrams directData pair1063 pair0867 867 pair_query0867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair0867 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1063
    pair0867 18 28 14 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1063.permutations pair_query0867.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1063 pair0867 1063 867 236 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1063 pair_query0867
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 14 34 28 66 2 12 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1220 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    34 14 28 174 3 14 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1240 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 34 18 174 3 12 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1890
    ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 14 18 66 2 22 3 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1910 ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0619
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1063_1063 :
    rowColumnCheck integerGrams directData pair1063 1063 = true :=
  row_decoded_column integerGrams directData pair1063 pair1063 1063 pair_query1063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair1063 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1063
    pair1063 18 28 18 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1063.permutations pair_query1063.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1063 pair1063 1063 1063 236 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1063 pair_query1063 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 28 28 0 0 18 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 28
    18 28 236 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1234 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 28 18 236 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1894
    ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 18 18 0 0 28 18 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1894 (by decide +kernel) )) scalar056_13)

theorem coefficient_1063_1201 :
    rowColumnCheck integerGrams directData pair1063 1201 = true :=
  row_decoded_column integerGrams directData pair1063 pair1201 1201 pair_query1201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1063 pair1201 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1063
    pair1201 18 28 21 25 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1063.permutations pair_query1201.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1063 pair1201 1063 1201 236 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1063 pair_query1201
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 25 28 204 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1227 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25 21 28 32 1 32 35 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1231 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 25 18 32 1 25 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1897
    ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 21 18 204 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1901 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1064_0167 :
    rowColumnCheck integerGrams directData pair1064 167 = true :=
  row_decoded_column integerGrams directData pair1064 pair0167 167 pair_query0167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair0167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1064 pair0167 18 29 2 36 0 0 0 0 0 pair_query1064.permutations pair_query0167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1064 pair0167 1064 167 232 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1064 pair_query0167 holo_map232 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 36 29 2 1 12 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 36 2 29 234 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1242 ordered_query0163 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2 36 18 234 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1945 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 2 18 2 1 26 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1979 ordered_query0152
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1042 (by decide +kernel) )) scalar065_10)

theorem coefficient_1064_0416 :
    rowColumnCheck integerGrams directData pair1064 416 = true :=
  row_decoded_column integerGrams directData pair1064 pair0416 416 pair_query0416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair0416 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1064
    pair0416 18 29 6 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1064.permutations pair_query0416.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1064 pair0416 1064 416 232 3 8 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1064 pair_query0416
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 6 35 29 6 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1212 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 35 6 29 238 3 14 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1241 ordered_query0431 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 35 18 238 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1949 ordered_query2363
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 6 18 6 2 23 3 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1978 ordered_query0420 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) )) scalar056_06)

theorem coefficient_1064_0649 :
    rowColumnCheck integerGrams directData pair1064 649 = true :=
  row_decoded_column integerGrams directData pair1064 pair0649 649 pair_query0649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair0649 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1064 pair0649 18 29 10 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1064.permutations
    pair_query0649.permutations (row_hnum_of_cached_queries integerGrams directData pair1064 pair0649 1064 649 232 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1064
    pair_query0649 holo_map232 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 10 34 29 70 2 12 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1216 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    34 10 29 174 3 14 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1240 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 34 18 174 3 13 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1953
    ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 34 10 18 70 2 23 3 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1977 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1064_0758 :
    rowColumnCheck integerGrams directData pair1064 758 = true :=
  row_decoded_column integerGrams directData pair1064 pair0758 758 pair_query0758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair0758 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1064 pair0758 18 29 12 32 0 0 0 0 0 pair_query1064.permutations pair_query0758.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1064 pair0758 1064 758 232 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1064 pair_query0758 holo_map232 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    12 32 29 202 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1218 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 32 12 29 34 1 22 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1238 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0886 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 32 18 34 1 16 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1955 ordered_query2162
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0672 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 12 18 202 3 15 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1975 ordered_query0822 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1064_0813 :
    rowColumnCheck integerGrams directData pair1064 813 = true :=
  row_decoded_column integerGrams directData pair1064 pair0813 813 pair_query0813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair0813 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1064
    pair0813 18 29 13 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1064.permutations pair_query0813.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1064 pair0813 1064 813 232 3 8 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1064 pair_query0813
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 13 33 29 194 3 9 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1219 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    33 13 29 42 2 22 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1239 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 33 18 42 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1956
    ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 13 18 194 3 15 4 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1976 ordered_query0889 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1064_0863 :
    rowColumnCheck integerGrams directData pair1064 863 = true :=
  row_decoded_column integerGrams directData pair1064 pair0863 863 pair_query0863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair0863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1064 pair0863 18 29 14 30 0 0 0 0 0 pair_query1064.permutations pair_query0863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1064 pair0863 1064 863 232 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1064 pair_query0863 holo_map232 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    14 30 29 66 2 12 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1220 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 30 14 29 170 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1236 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14 30 18 170 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1957 ordered_query2028 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 14 18 66 2 21 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1973
    ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )) scalar065_10)

theorem coefficient_1064_0916 :
    rowColumnCheck integerGrams directData pair1064 916 = true :=
  row_decoded_column integerGrams directData pair1064 pair0916 916 pair_query0916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair0916 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1064 pair0916 18 29 15 31 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1064.permutations
    pair_query0916.permutations (row_hnum_of_cached_queries integerGrams directData pair1064 pair0916 1064 916 232 3 8 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1064
    pair_query0916 holo_map232 holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 15 31 29 74 3 9 16 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1221 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    31 15 29 162 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1237 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15 31 18 162 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1958
    ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 31 15 18 74 3 15 4 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1974 ordered_query1023 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1064_1064 :
    rowColumnCheck integerGrams directData pair1064 1064 = true :=
  row_decoded_column integerGrams directData pair1064 pair1064 1064 pair_query1064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair1064 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1064
    pair1064 18 29 18 29 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1064.permutations pair_query1064.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1064 pair1064 1064 1064 232 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1064 pair_query1064 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 29 29 0 0 18 29 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 29
    18 29 232 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1235 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 29 18 232 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1961
    ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 18 18 0 0 29 18 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1972 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1961 (by decide +kernel) )) scalar056_13)

theorem coefficient_1064_1246 :
    rowColumnCheck integerGrams directData pair1064 1246 = true :=
  row_decoded_column integerGrams directData pair1064 pair1246 1246 pair_query1246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1064 pair1246 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1064
    pair1246 18 29 22 25 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1064.permutations pair_query1246.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1064 pair1246 1064 1246 232 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1064 pair_query1246
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 25 29 200 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1228 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25 22 29 32 1 32 36 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1231 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 25 18 32 1 26 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1965
    ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 22 18 200 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1968 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1065_0025 :
    rowColumnCheck integerGrams directData pair1065 25 = true :=
  row_decoded_column integerGrams directData pair1065 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair0025 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair0025 18 30 0 25 0 0 0 0 0 pair_query1065.permutations pair_query0025.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair0025 1065 25 170 2 11 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query0025 holo_map170 holo_dim2 holo_nums2 entry_holo2_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    0 25 30 138 2 17 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1206 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 25 0 30 32 1 32 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 25 18 32 1 10 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2010 ordered_query1693
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0422 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 25 0 18 138 2 24 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2035 ordered_query0018 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_1065_0092 :
    rowColumnCheck integerGrams directData pair1065 92 = true :=
  row_decoded_column integerGrams directData pair1065 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair0092 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1065 pair0092 18 30 1 26 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1065.permutations
    pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData pair1065 pair0092 1065 92 170 2 11 8 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1065
    pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 1 26 30 130 2 18 21 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1207 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    26 1 30 40 2 26 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1232 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 26 18 40 2 10 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2011 ordered_query1760 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 26 1 18 130 2 24 9 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query2036 ordered_query0085 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0681 (by decide +kernel) )) scalar056_03)

theorem coefficient_1065_0154 :
    rowColumnCheck integerGrams directData pair1065 154 = true :=
  row_decoded_column integerGrams directData pair1065 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair0154 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair0154 18 30 2 23 0 0 0 0 0 pair_query1065.permutations pair_query0154.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair0154 1065 154 170 2 11 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query0154 holo_map170 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 2 23 30 2 1 12 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 23 2 30 168 2 25 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1229 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 23 18 168 2 10 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2012 ordered_query1559
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 2 18 2 1 30 2 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1202 (by decide +kernel) )) scalar065_10)

theorem coefficient_1065_0219 :
    rowColumnCheck integerGrams directData pair1065 219 = true :=
  row_decoded_column integerGrams directData pair1065 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair0219 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065
    pair0219 18 30 3 24 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1065.permutations pair_query0219.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1065 pair0219 1065 219 170 2 11 9 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1065 pair_query0219
    holo_map170 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 3 24 30 10 2 18 21 28 1 1 34242231940427512342629963675 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query1209 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    24 3 30 160 2 26 1 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1230 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 24 18 160 2 10 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query2013 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0303 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 24 3 18 10 2 24 9 28 1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query2034 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0681 (by decide +kernel) )) scalar056_08)

theorem coefficient_1065_0408 :
    rowColumnCheck integerGrams directData pair1065 408 = true :=
  row_decoded_column integerGrams directData pair1065 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair0408 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair0408 18 30 6 27 0 0 0 0 0 pair_query1065.permutations pair_query0408.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair0408 1065 408 170 2 11 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query0408 holo_map170 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 6 27 30 6 2 12 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1212 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 27 6 30 172 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1233 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 27 18 172 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 6 18 6 2 24 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query0420 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_1065_0643 :
    rowColumnCheck integerGrams directData pair1065 643 = true :=
  row_decoded_column integerGrams directData pair1065 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair0643 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair0643 18 30 10 28 0 0 0 0 0 pair_query1065.permutations pair_query0643.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair0643 1065 643 170 2 11 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query0643 holo_map170 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 10 28 30 70 2 12 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1216 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 28 10 30 236 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1234 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10 28 18 236 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2020 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 10 18 70 2 24 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2038 ordered_query0688 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_1065_0862 :
    rowColumnCheck integerGrams directData pair1065 862 = true :=
  row_decoded_column integerGrams directData pair1065 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair0862 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair0862 18 30 14 29 0 0 0 0 0 pair_query1065.permutations pair_query0862.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair0862 1065 862 170 2 11 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query0862 holo_map170 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 14 29 30 66 2 12 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1220 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0357 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 29 14 30 232 3 16 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1235 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14 29 18 232 3 7 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 14 18 66 2 24 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query0956 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0675 (by decide +kernel) )) scalar065_10)

theorem coefficient_1065_0968 :
    rowColumnCheck integerGrams directData pair1065 968 = true :=
  row_decoded_column integerGrams directData pair1065 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair0968 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1065 pair0968 18 30 16 32 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1065.permutations
    pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData pair1065 pair0968 1065 968 170 2 11 10 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1065 pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 32 30 136 1 14 16 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1222 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0576 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 32 16 30 34 1 22 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1238 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0900 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 32 18 34 1 30 32 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2026 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 16 18 136 1 6 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query2042
    ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0244 (by decide +kernel) )) scalar056_09)

theorem coefficient_1065_1019 :
    rowColumnCheck integerGrams directData pair1065 1019 = true :=
  row_decoded_column integerGrams directData pair1065 pair1019 1019 pair_query1019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair1019 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair1019 18 30 17 33 0 0 0 0 0 pair_query1065.permutations pair_query1019.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair1019 1065 1019 170 2 11 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query1019 holo_map170 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 17 33 30 128 1 24 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0976 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 33 17 30 42 2 22 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1239 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 33 18 42 2 24 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query2229 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 17 18 128 1 6 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2043 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0274 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
