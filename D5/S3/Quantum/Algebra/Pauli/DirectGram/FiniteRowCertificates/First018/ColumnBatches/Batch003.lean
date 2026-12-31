/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch003.coefficient_1065_1065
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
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

theorem coefficient_1065_1065 :
    rowColumnCheck integerGrams directData pair1065 1065 = true :=
  row_decoded_column integerGrams directData pair1065 pair1065 1065 pair_query1065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair1065 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1065 pair1065 18 30 18 30 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1065.permutations
    pair_query1065.permutations (row_hnum_of_cached_queries integerGrams directData pair1065 pair1065 1065 1065 170 2 11 11 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1065 pair_query1065 holo_map170 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 30 30 0 0 18 30 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1224 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 30 18 30 170 2 21 21 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query1236 ordered_query1236 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 30 18 170 2 24 24 28 (-1) (-1) 63739462047788371925818057320
    63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query2028 ordered_query2028 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 30 18 18 0 0 30 18 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2040 ordered_query1224
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2028 (by decide +kernel) )) scalar056_14)

theorem coefficient_1065_1114 :
    rowColumnCheck integerGrams directData pair1065 1114 = true :=
  row_decoded_column integerGrams directData pair1065 pair1114 1114 pair_query1114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair1114 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair1114 18 30 19 31 0 0 0 0 0 pair_query1065.permutations pair_query1114.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair1114 1065 1114 170 2 11 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query1114 holo_map170 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 19 31 30 8 1 24 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1225 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0976 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 31 19 30 162 2 22 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1237 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 31 18 162 2 24 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query2095 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 19 18 8 1 6 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041
    ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0274 (by decide +kernel) )) scalar065_10)

theorem coefficient_1065_1878 :
    rowColumnCheck integerGrams directData pair1065 1878 = true :=
  row_decoded_column integerGrams directData pair1065 pair1878 1878 pair_query1878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair1878 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair1878 18 30 39 45 0 0 0 0 0 pair_query1065.permutations pair_query1878.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair1878 1065 1878 170 2 11 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query1878 holo_map170 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 39 45 30 3 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1245 ordered_query3045 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 45 39 30 169 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1251 ordered_query2643 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 39 45 18 169 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2049 ordered_query3033
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 45 39 18 3 2 9 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2055 ordered_query2631 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1065_2113 :
    rowColumnCheck integerGrams directData pair1065 2113 = true :=
  row_decoded_column integerGrams directData pair1065 pair2113 2113 pair_query2113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair2113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair2113 18 30 49 55 0 0 0 0 0 pair_query1065.permutations pair_query2113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair2113 1065 2113 170 2 11 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query2113 holo_map170 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 49 55 30 19 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1255 ordered_query3715 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 55 49 30 185 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1261 ordered_query3313 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 49 55 18 185 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2059 ordered_query3703
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 55 49 18 19 2 9 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2065 ordered_query3301 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1065_2248 :
    rowColumnCheck integerGrams directData pair1065 2248 = true :=
  row_decoded_column integerGrams directData pair1065 pair2248 2248 pair_query2248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1065 pair2248 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1065 pair2248 18 30 59 65 0 0 0 0 0 pair_query1065.permutations pair_query2248.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1065 pair2248 1065 2248 170 2 11 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1065 pair_query2248 holo_map170 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 59 65 30 18 2 3 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1265 ordered_query4385 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 65 59 30 184 3 6 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1271 ordered_query3983 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 59 65 18 184 3 1 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2069 ordered_query4373
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 65 59 18 18 2 9 12 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2075 ordered_query3971 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_1066_0026 :
    rowColumnCheck integerGrams directData pair1066 26 = true :=
  row_decoded_column integerGrams directData pair1066 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair0026 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1066
    pair0026 18 31 0 26 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1066.permutations pair_query0026.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1066 pair0026 1066 26 162 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1066 pair_query0026 holo_map162 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 0 26 31 138 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query1206 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 26 0 31 40 2 26 0 28 (-1)
    1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1232 ordered_query0031 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 26 18 40 2 17 23 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2077
    ordered_query1760 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 0 18 138 2 26 0 28
    (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2103 ordered_query0018 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728
    (by decide +kernel) )) scalar056_04)

theorem coefficient_1066_0091 :
    rowColumnCheck integerGrams directData pair1066 91 = true :=
  row_decoded_column integerGrams directData pair1066 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair0091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1066 pair0091 18 31 1 25 0 0 0 0 0 pair_query1066.permutations pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1066 pair0091 1066 91 162 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1066 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    1 25 31 130 2 18 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1207 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 25 1 31 32 1 32 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query0098 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 25 18 32 1 11 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2078 ordered_query1693
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0462 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 1 18 130 2 27 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2102 ordered_query0085 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_1066_0155 :
    rowColumnCheck integerGrams directData pair1066 155 = true :=
  row_decoded_column integerGrams directData pair1066 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair0155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1066 pair0155 18 31 2 24 0 0 0 0 0 pair_query1066.permutations pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1066 pair0155 1066 155 162 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1066 pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 2 24 31 2 1 12 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0501 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 24 2 31 160 2 26 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1230 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 24 18 160 2 19 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query1626
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 2 18 2 1 31 2 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2101 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1242 (by decide +kernel) )) scalar065_10)

theorem coefficient_1066_0218 :
    rowColumnCheck integerGrams directData pair1066 218 = true :=
  row_decoded_column integerGrams directData pair1066 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair0218 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1066 pair0218 18 31 3 23 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1066.permutations
    pair_query0218.permutations (row_hnum_of_cached_queries integerGrams directData pair1066 pair0218 1066 218 162 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1066
    pair_query0218 holo_map162 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 3 23 31 10 2 18 20 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1209 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    23 3 31 168 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1229 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 23 18 168 2 18 20 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2080 ordered_query1559 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 23 3 18 10 2 25 9 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2100 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_12)

theorem coefficient_1066_0468 :
    rowColumnCheck integerGrams directData pair1066 468 = true :=
  row_decoded_column integerGrams directData pair1066 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair0468 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1066 pair0468 18 31 7 27 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1066.permutations
    pair_query0468.permutations (row_hnum_of_cached_queries integerGrams directData pair1066 pair0468 1066 468 162 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1066
    pair_query0468 holo_map162 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 7 27 31 14 3 9 15 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1213 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    27 7 31 172 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1233 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 27 18 172 3 9 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2084 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    27 7 18 14 3 16 4 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2104 ordered_query0487 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_1066_0699 :
    rowColumnCheck integerGrams directData pair1066 699 = true :=
  row_decoded_column integerGrams directData pair1066 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair0699 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1066 pair0699 18 31 11 28 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1066.permutations
    pair_query0699.permutations (row_hnum_of_cached_queries integerGrams directData pair1066 pair0699 1066 699 162 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1066
    pair_query0699 holo_map162 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 28 31 78 3 9 15 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1217 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    28 11 31 236 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1234 ordered_query0768 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 11 28 18 236 3 9 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2088 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    28 11 18 78 3 16 4 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2105 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_1066_0914 :
    rowColumnCheck integerGrams directData pair1066 914 = true :=
  row_decoded_column integerGrams directData pair1066 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair0914 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1066 pair0914 18 31 15 29 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1066.permutations
    pair_query0914.permutations (row_hnum_of_cached_queries integerGrams directData pair1066 pair0914 1066 914 162 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1066
    pair_query0914 holo_map162 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 15 29 31 74 3 9 15 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1221 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    29 15 31 232 3 16 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1235 ordered_query1036 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 15 29 18 232 3 9 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2092 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    29 15 18 74 3 16 4 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2106 ordered_query1023 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0292 (by decide +kernel) )) scalar063_02)

theorem coefficient_1066_0969 :
    rowColumnCheck integerGrams directData pair1066 969 = true :=
  row_decoded_column integerGrams directData pair1066 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair0969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1066 pair0969 18 31 16 33 0 0 0 0 0 pair_query1066.permutations pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1066 pair0969 1066 969 162 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1066 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 16 33 31 136 1 14 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0596 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 33 16 31 42 2 22 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1239 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 33 18 42 2 25 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2093 ordered_query2229 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 16 18 136 1 26 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query2110 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1044 (by decide +kernel) )) scalar065_10)

theorem coefficient_1066_1018 :
    rowColumnCheck integerGrams directData pair1066 1018 = true :=
  row_decoded_column integerGrams directData pair1066 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair1018 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1066 pair1018 18 31 17 32 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1066.permutations
    pair_query1018.permutations (row_hnum_of_cached_queries integerGrams directData pair1066 pair1018 1066 1018 162 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1066
    pair_query1018 holo_map162 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 32 31 128 1 24 26 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1223 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0986 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 32 17 31 34 1 22 21 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1238 ordered_query1170
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0901 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 32 18 34 1 31 32 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2094 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 17 18 128 1 36 34 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2109
    ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1474 (by decide +kernel) )) scalar056_11)

theorem coefficient_1066_1066 :
    rowColumnCheck integerGrams directData pair1066 1066 = true :=
  row_decoded_column integerGrams directData pair1066 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair1066 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1066
    pair1066 18 31 18 31 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1066.permutations pair_query1066.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1066 pair1066 1066 1066 162 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1066 pair_query1066 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 31 31 0 0 18 31 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 31
    18 31 162 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1237 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 31 18 162 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2095
    ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 18 18 0 0 31 18 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2108 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2095 (by decide +kernel) )) scalar056_15)

theorem coefficient_1066_1113 :
    rowColumnCheck integerGrams directData pair1066 1113 = true :=
  row_decoded_column integerGrams directData pair1066 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair1113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1066 pair1113 18 31 19 30 0 0 0 0 0 pair_query1066.permutations pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1066 pair1113 1066 1113 162 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1066 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 19 30 31 8 1 24 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1225 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 30 19 31 170 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1236 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 30 18 170 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2096 ordered_query2028 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 19 18 8 1 16 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107
    ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1066_1905 :
    rowColumnCheck integerGrams directData pair1066 1905 = true :=
  row_decoded_column integerGrams directData pair1066 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair1905 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1066 pair1905 18 31 40 45 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1066.permutations
    pair_query1905.permutations (row_hnum_of_cached_queries integerGrams directData pair1066 pair1905 1066 1905 162 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1066
    pair_query1905 holo_map162 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 40 45 31 11 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1246 ordered_query3046 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    45 40 31 169 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1251 ordered_query2711 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 40 45 18 169 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2117 ordered_query3033 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 45 40 18 11 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2122 ordered_query2698 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_1066_2130 :
    rowColumnCheck integerGrams directData pair1066 2130 = true :=
  row_decoded_column integerGrams directData pair1066 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair2130 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1066 pair2130 18 31 50 55 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1066.permutations
    pair_query2130.permutations (row_hnum_of_cached_queries integerGrams directData pair1066 pair2130 1066 2130 162 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1066
    pair_query2130 holo_map162 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 50 55 31 27 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1256 ordered_query3716 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    55 50 31 185 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1261 ordered_query3381 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 50 55 18 185 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2127 ordered_query3703 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 55 50 18 27 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2132 ordered_query3368 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_1066_2255 :
    rowColumnCheck integerGrams directData pair1066 2255 = true :=
  row_decoded_column integerGrams directData pair1066 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1066 pair2255 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1066 pair2255 18 31 60 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1066.permutations
    pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData pair1066 pair2255 1066 2255 162 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1066
    pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 60 65 31 26 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1266 ordered_query4386 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 18 65 60 31 184 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1271 ordered_query4051 First066Data.first066_mixed_map184
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 60 65 18 184 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2137 ordered_query4373 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 65 60 18 26 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2142 ordered_query4038
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_1067_0023 :
    rowColumnCheck integerGrams directData pair1067 23 = true :=
  row_decoded_column integerGrams directData pair1067 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair0023 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair0023 18 32 0 23 0 0 0 0 0 pair_query1067.permutations pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair0023 1067 23 34 1 12 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    0 23 32 138 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1206 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 23 0 32 168 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1229 ordered_query0032 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 23 18 168 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2144 ordered_query1559
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 0 18 138 2 25 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2167 ordered_query0018 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_0090 :
    rowColumnCheck integerGrams directData pair1067 90 = true :=
  row_decoded_column integerGrams directData pair1067 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair0090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair0090 18 32 1 24 0 0 0 0 0 pair_query1067.permutations pair_query0090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair0090 1067 90 34 1 12 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query0090 holo_map034 holo_dim1 holo_nums1 entry_holo1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    1 24 32 130 2 18 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1207 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 24 1 32 160 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1230 ordered_query0099 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 1 24 18 160 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2145 ordered_query1626
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 24 1 18 130 2 26 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2168 ordered_query0085 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_0156 :
    rowColumnCheck integerGrams directData pair1067 156 = true :=
  row_decoded_column integerGrams directData pair1067 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair0156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair0156 18 32 2 25 0 0 0 0 0 pair_query1067.permutations pair_query0156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair0156 1067 156 34 1 12 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query0156 holo_map034 holo_dim1 holo_nums1 entry_holo1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 25 32 2 1 12 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0502 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 25 2 32 32 1 32 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query0166 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 25 18 32 1 12 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2146 ordered_query1693
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 2 18 2 1 32 2 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2169 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1282 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_0221 :
    rowColumnCheck integerGrams directData pair1067 221 = true :=
  row_decoded_column integerGrams directData pair1067 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair0221 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair0221 18 32 3 26 0 0 0 0 0 pair_query1067.permutations pair_query0221.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair0221 1067 221 34 1 12 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query0221 holo_map034 holo_dim1 holo_nums1 entry_holo1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    3 26 32 10 2 18 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1209 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 26 3 32 40 2 26 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1232 ordered_query0233 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 3 26 18 40 2 18 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2147 ordered_query1760
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 3 18 10 2 26 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2170 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_0285 :
    rowColumnCheck integerGrams directData pair1067 285 = true :=
  row_decoded_column integerGrams directData pair1067 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair0285 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair0285 18 32 4 27 0 0 0 0 0 pair_query1067.permutations pair_query0285.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair0285 1067 285 34 1 12 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query0285 holo_map034 holo_dim1 holo_nums1 entry_holo1_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    4 27 32 142 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1210 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 27 4 32 172 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1233 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 27 18 172 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2148 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 4 18 142 3 16 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2171 ordered_query0286 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_0528 :
    rowColumnCheck integerGrams directData pair1067 528 = true :=
  row_decoded_column integerGrams directData pair1067 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair0528 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair0528 18 32 8 28 0 0 0 0 0 pair_query1067.permutations pair_query0528.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair0528 1067 528 34 1 12 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query0528 holo_map034 holo_dim1 holo_nums1 entry_holo1_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    8 28 32 206 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1214 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 28 8 32 236 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1234 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 8 28 18 236 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2152 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 28 8 18 206 3 16 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2172 ordered_query0554 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_0755 :
    rowColumnCheck integerGrams directData pair1067 755 = true :=
  row_decoded_column integerGrams directData pair1067 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair0755 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair0755 18 32 12 29 0 0 0 0 0 pair_query1067.permutations pair_query0755.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair0755 1067 755 34 1 12 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query0755 holo_map034 holo_dim1 holo_nums1 entry_holo1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    12 29 32 202 3 8 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1218 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 29 12 32 232 3 16 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1235 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 29 18 232 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2156 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 12 18 202 3 16 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2173 ordered_query0822 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_0966 :
    rowColumnCheck integerGrams directData pair1067 966 = true :=
  row_decoded_column integerGrams directData pair1067 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair0966 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair0966 18 32 16 30 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1067.permutations
    pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair0966 1067 966 34 1 12 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1067 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 30 32 136 1 14 6 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1222 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 30 16 32 170 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1236 ordered_query1104 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 30 18 170 2 25 24 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2160 ordered_query2028 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 30 16 18 136 1 16 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2174 ordered_query1090 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0644 (by decide +kernel) )) scalar065_11)

theorem coefficient_1067_1017 :
    rowColumnCheck integerGrams directData pair1067 1017 = true :=
  row_decoded_column integerGrams directData pair1067 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1017 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair1017 18 32 17 31 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1067.permutations
    pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair1017 1067 1017 34 1 12 11 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1067
    pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 31 32 128 1 24 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1223 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    31 17 32 162 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1237 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 31 18 162 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2161
    ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 17 18 128 1 26 34 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2175 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1074
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1067_1067 :
    rowColumnCheck integerGrams directData pair1067 1067 = true :=
  row_decoded_column integerGrams directData pair1067 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1067 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067
    pair1067 18 32 18 32 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1067.permutations pair_query1067.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1067 pair1067 1067 1067 34 1 12 12 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query1067 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 32 32 0 0 18 32 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 32
    18 32 34 1 22 22 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1238 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0902 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 32 18 34 1 32 32 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query2162 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1312 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 32 18 18 0 0 32 18 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query2176 ordered_query1224 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2162 (by decide +kernel) )) scalar065_14)

theorem coefficient_1067_1116 :
    rowColumnCheck integerGrams directData pair1067 1116 = true :=
  row_decoded_column integerGrams directData pair1067 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1116 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair1116 18 32 19 33 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1067.permutations
    pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair1116 1067 1116 34 1 12 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1067
    pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 33 32 8 1 24 36 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1225 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    33 19 32 42 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1239 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 33 18 42 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query2163 ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    33 19 18 8 1 26 34 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2177 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1074 (by decide +kernel) )) scalar065_13)

theorem coefficient_1067_1164 :
    rowColumnCheck integerGrams directData pair1067 1164 = true :=
  row_decoded_column integerGrams directData pair1067 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1164 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair1164 18 32 20 34 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1067.permutations
    pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair1164 1067 1164 34 1 12 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1067 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 34 32 140 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1226 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 34 20 32 174 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1240 ordered_query1372 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 34 18 174 3 16 17 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2164 ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 34 20 18 140 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2178 ordered_query1358 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_1067_1211 :
    rowColumnCheck integerGrams directData pair1067 1211 = true :=
  row_decoded_column integerGrams directData pair1067 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1211 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair1211 18 32 21 35 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1067.permutations
    pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair1211 1067 1211 34 1 12 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1067 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 35 32 204 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1227 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 35 21 32 238 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1241 ordered_query1439 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 35 18 238 3 16 17 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2165 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 35 21 18 204 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2179 ordered_query1425 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_1067_1257 :
    rowColumnCheck integerGrams directData pair1067 1257 = true :=
  row_decoded_column integerGrams directData pair1067 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1257 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair1257 18 32 22 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1067.permutations
    pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair1257 1067 1257 34 1 12 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1067 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 36 32 200 2 2 13 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1228 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 36 22 32 234 3 14 15 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1242 ordered_query1506 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 36 18 234 3 16 17 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2166 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 36 22 18 200 2 4 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2180 ordered_query1492 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0123 (by decide +kernel) )) scalar065_12)

theorem coefficient_1067_1821 :
    rowColumnCheck integerGrams directData pair1067 1821 = true :=
  row_decoded_column integerGrams directData pair1067 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair1821 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair1821 18 32 37 45 0 0 0 0 0 pair_query1067.permutations pair_query1821.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair1821 1067 1821 34 1 12 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query1821 holo_map034 holo_dim1 holo_nums1 entry_holo1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 37 45 32 139 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1243 ordered_query3047 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 45 37 32 169 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1251 ordered_query2511 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 37 45 18 169 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2181 ordered_query3033
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 45 37 18 139 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2189 ordered_query2497 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_2004 :
    rowColumnCheck integerGrams directData pair1067 2004 = true :=
  row_decoded_column integerGrams directData pair1067 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2004 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair2004 18 32 44 46 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1067.permutations
    pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair2004 1067 2004 34 1 12 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1067 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 44 46 32 137 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1250 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 46 44 32 171 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1252 ordered_query2980 mixed_map171
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 44 46 18 171 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2188 ordered_query3100 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 46 44 18 137 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2190 ordered_query2966 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1067_2076 :
    rowColumnCheck integerGrams directData pair1067 2076 = true :=
  row_decoded_column integerGrams directData pair1067 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2076 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair2076 18 32 47 55 0 0 0 0 0 pair_query1067.permutations pair_query2076.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair2076 1067 2076 34 1 12 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query2076 holo_map034 holo_dim1 holo_nums1 entry_holo1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 47 55 32 155 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1253 ordered_query3717 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 55 47 32 185 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1261 ordered_query3181 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 47 55 18 185 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2191 ordered_query3703
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 55 47 18 155 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2199 ordered_query3167 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_2189 :
    rowColumnCheck integerGrams directData pair1067 2189 = true :=
  row_decoded_column integerGrams directData pair1067 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2189 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair2189 18 32 54 56 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1067.permutations
    pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair2189 1067 2189 34 1 12 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1067 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 54 56 32 153 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1260 ordered_query3784 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 56 54 32 187 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1262 ordered_query3650 mixed_map187
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 54 56 18 187 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2198 ordered_query3770 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 56 54 18 153 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2200 ordered_query3636 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1067_2231 :
    rowColumnCheck integerGrams directData pair1067 2231 = true :=
  row_decoded_column integerGrams directData pair1067 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1067 pair2231 18 32 57 65 0 0 0 0 0 pair_query1067.permutations pair_query2231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1067 pair2231 1067 2231 34 1 12 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1067 pair_query2231 holo_map034 holo_dim1 holo_nums1 entry_holo1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    18 57 65 32 154 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1263 ordered_query4387 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 65 57 32 184 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1271 ordered_query3851 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 57 65 18 184 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2201 ordered_query4373
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 65 57 18 154 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2209 ordered_query3837 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1067_2274 :
    rowColumnCheck integerGrams directData pair1067 2274 = true :=
  row_decoded_column integerGrams directData pair1067 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1067 pair2274 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1067 pair2274 18 32 64 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1067.permutations
    pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData pair1067 pair2274 1067 2274 34 1 12 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1067 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 64 66 32 152 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1270 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 66 64 32 186 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1272 ordered_query4320
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 64 66 18 186 3 6 13 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2208 ordered_query4440 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 66 64 18 152 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2210
    ordered_query4306 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1068_0024 :
    rowColumnCheck integerGrams directData pair1068 24 = true :=
  row_decoded_column integerGrams directData pair1068 pair0024 24 pair_query0024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0024 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1068 pair0024 18 33 0 24 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1068.permutations
    pair_query0024.permutations (row_hnum_of_cached_queries integerGrams directData pair1068 pair0024 1068 24 42 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1068
    pair_query0024 holo_map042 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 0 24 33 138 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1206 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    24 0 33 160 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1230 ordered_query0033 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 24 18 160 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2211 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 24 0 18 138 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2235 ordered_query0018 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) )) scalar056_10)

theorem coefficient_1068_0089 :
    rowColumnCheck integerGrams directData pair1068 89 = true :=
  row_decoded_column integerGrams directData pair1068 pair0089 89 pair_query0089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0089 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692) +
    (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068
    pair0089 18 33 1 23 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1068.permutations pair_query0089.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1068 pair0089 1068 89 42 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0089 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 1 23 33 130 2 18 20 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1207 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 23 1 33 168 2 25 8 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1229 ordered_query0100 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 1 23 18 168 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2212
    ordered_query1559 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 23 1 18 130 2 25 9 28
    1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2234 ordered_query0085 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1068_0157 :
    rowColumnCheck integerGrams directData pair1068 157 = true :=
  row_decoded_column integerGrams directData pair1068 pair0157 157 pair_query0157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068 pair0157 18 33 2 26 0 0 0 0 0 pair_query1068.permutations pair_query0157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1068 pair0157 1068 157 42 2 12 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0157 holo_map042 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 26 33 2 1 12 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0503 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 26 2 33 40 2 26 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1232 ordered_query0167 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 2 26 18 40 2 19 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2213 ordered_query1760
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 2 18 2 1 33 2 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2237 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1322 (by decide +kernel) )) scalar065_10)

theorem coefficient_1068_0220 :
    rowColumnCheck integerGrams directData pair1068 220 = true :=
  row_decoded_column integerGrams directData pair1068 pair0220 220 pair_query0220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068 pair0220 18 33 3 25 0 0 0 0 0 pair_query1068.permutations pair_query0220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1068 pair0220 1068 220 42 2 12 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0220 holo_map042 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    3 25 33 10 2 18 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1209 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 25 3 33 32 1 32 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 25 18 32 1 13 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2214 ordered_query1693
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 25 3 18 10 2 27 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2236 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_1068_0347 :
    rowColumnCheck integerGrams directData pair1068 347 = true :=
  row_decoded_column integerGrams directData pair1068 pair0347 347 pair_query0347.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0347 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068
    pair0347 18 33 5 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1068.permutations pair_query0347.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1068 pair0347 1068 347 42 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0347 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 27 33 134 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1211 ordered_query1842 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 27 5 33 172 3 16 3 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1233 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 27 18 172 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2216 ordered_query1827
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 27 5 18 134 3 16 4 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2238 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_01)

theorem coefficient_1068_0586 :
    rowColumnCheck integerGrams directData pair1068 586 = true :=
  row_decoded_column integerGrams directData pair1068 pair0586 586 pair_query0586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0586 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068
    pair0586 18 33 9 28 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1068.permutations pair_query0586.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1068 pair0586 1068 586 42 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0586 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 28 33 198 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1215 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 28 9 33 236 3 16 3 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1234 ordered_query0636 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 9 28 18 236 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2220 ordered_query1894
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 28 9 18 198 3 16 4 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2239 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292 (by decide +kernel) )) scalar063_01)

theorem coefficient_1068_0809 :
    rowColumnCheck integerGrams directData pair1068 809 = true :=
  row_decoded_column integerGrams directData pair1068 pair0809 809 pair_query0809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0809 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068
    pair0809 18 33 13 29 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1068.permutations pair_query0809.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1068 pair0809 1068 809 42 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0809 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 13 29 33 194 3 9 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1219 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 29 13 33 232 3 16 3 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1235 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 29 18 232 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2224 ordered_query1961
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 13 18 194 3 16 4 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2240 ordered_query0889 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0292
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1068_0967 :
    rowColumnCheck integerGrams directData pair1068 967 = true :=
  row_decoded_column integerGrams directData pair1068 pair0967 967 pair_query0967.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair0967 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068 pair0967 18 33 16 31 0 0 0 0 0 pair_query1068.permutations pair_query0967.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1068 pair0967 1068 967 42 2 12 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query0967 holo_map042 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 18 16 31 33 136 1 14 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 31 16 33 162 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1237 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 31 18 162 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2227 ordered_query2095 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 16 18 136 1 36 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query2242 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1068_1016 :
    rowColumnCheck integerGrams directData pair1068 1016 = true :=
  row_decoded_column integerGrams directData pair1068 pair1016 1016 pair_query1016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair1016 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068 pair1016 18 33 17 30 0 0 0 0 0 pair_query1068.permutations pair_query1016.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1068 pair1016 1068 1016 42 2 12 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query1016 holo_map042 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 18 17 30 33 128 1 24 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 30 17 33 170 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1236 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 30 18 170 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2228 ordered_query2028 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 17 18 128 1 16 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2241 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1068_1068 :
    rowColumnCheck integerGrams directData pair1068 1068 = true :=
  row_decoded_column integerGrams directData pair1068 pair1068 1068 pair_query1068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair1068 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068
    pair1068 18 33 18 33 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1068.permutations pair_query1068.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1068 pair1068 1068 1068 42 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query1068 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 33 33 0 0 18 33 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 33
    18 33 42 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1239 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 33 18 42 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2229
    ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 18 18 0 0 33 18 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2244 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2229 (by decide +kernel) )) scalar056_15)

theorem coefficient_1068_1115 :
    rowColumnCheck integerGrams directData pair1068 1115 = true :=
  row_decoded_column integerGrams directData pair1068 pair1115 1115 pair_query1115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair1115 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1068 pair1115 18 33 19 32 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1068.permutations
    pair_query1115.permutations (row_hnum_of_cached_queries integerGrams directData pair1068 pair1115 1068 1115 42 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query1068 pair_query1115 holo_map042 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 32 33 8 1 24 26 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1225 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0986 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 32 19 33 34 1 22 23 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1238 ordered_query1306
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0903 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 32 18 34 1 33 32 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2230 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 19 18 8 1 36 34 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2243
    ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1474 (by decide +kernel) )) scalar056_11)

theorem coefficient_1068_1850 :
    rowColumnCheck integerGrams directData pair1068 1850 = true :=
  row_decoded_column integerGrams directData pair1068 pair1850 1850 pair_query1850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair1850 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068
    pair1850 18 33 38 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1068.permutations pair_query1850.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1068 pair1850 1068 1850 42 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query1850 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 38 45 33 131 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1244 ordered_query3048 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 45 38 33 169 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1251 ordered_query2579 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 38 45 18 169 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2249
    ordered_query3033 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 45 38 18 131 3 6 10
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2256 ordered_query2564 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1068_2095 :
    rowColumnCheck integerGrams directData pair1068 2095 = true :=
  row_decoded_column integerGrams directData pair1068 pair2095 2095 pair_query2095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair2095 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068
    pair2095 18 33 48 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1068.permutations pair_query2095.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1068 pair2095 1068 2095 42 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query2095 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 48 55 33 147 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1254 ordered_query3718 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 55 48 33 185 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1261 ordered_query3249 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 48 55 18 185 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2259
    ordered_query3703 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 55 48 18 147 3 6 10
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2266 ordered_query3234 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1068_2240 :
    rowColumnCheck integerGrams directData pair1068 2240 = true :=
  row_decoded_column integerGrams directData pair1068 pair2240 2240 pair_query2240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1068 pair2240 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1068
    pair2240 18 33 58 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1068.permutations pair_query2240.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1068 pair2240 1068 2240 42 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1068 pair_query2240 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 58 65 33 146 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1264 ordered_query4388 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 65
    58 33 184 3 6 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1271 ordered_query3919 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 58 65 18 184 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2269 ordered_query4373 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 65 58 18 146 3 6 10 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2276 ordered_query3904 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_1069_0158 :
    rowColumnCheck integerGrams directData pair1069 158 = true :=
  row_decoded_column integerGrams directData pair1069 pair0158 158 pair_query0158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair0158 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1069 pair0158 18 34 2 27 0 0 0 0 0 pair_query1069.permutations pair_query0158.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1069 pair0158 1069 158 174 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1069 pair_query0158 holo_map174 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 27 34 2 1 12 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0504 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 27 2 34 172 3 16 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1233 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 27 18 172 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2280 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 2 18 2 1 34 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2305 ordered_query0152
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1362 (by decide +kernel) )) scalar065_10)

theorem coefficient_1069_0283 :
    rowColumnCheck integerGrams directData pair1069 283 = true :=
  row_decoded_column integerGrams directData pair1069 pair0283 283 pair_query0283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair0283 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1069 pair0283 18 34 4 25 0 0 0 0 0 pair_query1069.permutations pair_query0283.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1069 pair0283 1069 283 174 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1069 pair_query0283 holo_map174 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    4 25 34 142 3 8 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1210 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 25 4 34 32 1 32 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 25 18 32 1 14 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2282 ordered_query1693
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 4 18 142 3 17 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2303 ordered_query0286 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_1069_0346 :
    rowColumnCheck integerGrams directData pair1069 346 = true :=
  row_decoded_column integerGrams directData pair1069 pair0346 346 pair_query0346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair0346 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1069 pair0346 18 34 5 26 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1069.permutations
    pair_query0346.permutations (row_hnum_of_cached_queries integerGrams directData pair1069 pair0346 1069 346 174 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1069
    pair_query0346 holo_map174 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 26 34 134 3 9 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1211 ordered_query1776 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    26 5 34 40 2 26 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1232 ordered_query0369 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 5 26 18 40 2 11 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2283 ordered_query1760 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 26 5 18 134 3 17 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2304 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_01)

theorem coefficient_1069_0404 :
    rowColumnCheck integerGrams directData pair1069 404 = true :=
  row_decoded_column integerGrams directData pair1069 pair0404 404 pair_query0404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair0404 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1069 pair0404 18 34 6 23 0 0 0 0 0 pair_query1069.permutations pair_query0404.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1069 pair0404 1069 404 174 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1069 pair_query0404 holo_map174 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    6 23 34 6 2 12 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1212 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 23 6 34 168 2 25 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1229 ordered_query0436 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 6 23 18 168 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2284 ordered_query1559
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 6 18 6 2 25 3 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2301 ordered_query0420 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_1069_0465 :
    rowColumnCheck integerGrams directData pair1069 465 = true :=
  row_decoded_column integerGrams directData pair1069 pair0465 465 pair_query0465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair0465 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1069
    pair0465 18 34 7 24 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1069.permutations pair_query0465.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1069 pair0465 1069 465 174 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1069 pair_query0465
    holo_map174 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 7 24 34 14 3 9 14 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1213 ordered_query1642 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    24 7 34 160 2 26 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1230 ordered_query0503 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0730 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 7 24 18 160 2 11 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2285 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0331 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 24 7 18 14 3 17 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2302 ordered_query0487 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_05)

theorem coefficient_1069_0644 :
    rowColumnCheck integerGrams directData pair1069 644 = true :=
  row_decoded_column integerGrams directData pair1069 pair0644 644 pair_query0644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair0644 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1069 pair0644 18 34 10 29 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1069.permutations
    pair_query0644.permutations (row_hnum_of_cached_queries integerGrams directData pair1069 pair0644 1069 644 174 3 7 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1069
    pair_query0644 holo_map174 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 10 29 34 70 2 12 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1216 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    29 10 34 232 3 16 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1235 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 29 18 232 3 13 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2288 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    29 10 18 70 2 26 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2307 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0731 (by decide +kernel) )) scalar056_02)

theorem coefficient_1069_0861 :
    rowColumnCheck integerGrams directData pair1069 861 = true :=
  row_decoded_column integerGrams directData pair1069 pair0861 861 pair_query0861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair0861 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1069
    pair0861 18 34 14 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1069.permutations pair_query0861.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1069 pair0861 1069 861 174 3 7 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1069 pair_query0861 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 14 28 34 66 2 12 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1220 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 28 14 34 236 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1234 ordered_query0972 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 14 28 18 236 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2292 ordered_query1894
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 14 18 66 2 27 3 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2306 ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) )) scalar056_06)

theorem coefficient_1069_1069 :
    rowColumnCheck integerGrams directData pair1069 1069 = true :=
  row_decoded_column integerGrams directData pair1069 pair1069 1069 pair_query1069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair1069 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1069
    pair1069 18 34 18 34 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1069.permutations pair_query1069.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1069 pair1069 1069 1069 174 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1069 pair_query1069 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 18 34 34 0 0 18 34 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1224 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 34
    18 34 174 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1240 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 34 18 174 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2296
    ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 18 18 0 0 34 18 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2312 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2296 (by decide +kernel) )) scalar056_13)

theorem coefficient_1069_1162 :
    rowColumnCheck integerGrams directData pair1069 1162 = true :=
  row_decoded_column integerGrams directData pair1069 pair1162 1162 pair_query1162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1069 pair1162 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1069
    pair1162 18 34 20 32 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1069.permutations pair_query1162.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1069 pair1162 1069 1162 174 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1069 pair_query1162
    holo_map174 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 32 34 140 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1226 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 32 20 34 34 1 22 24 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1238 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0904 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20 32 18 34 1 34 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2298
    ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1392 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 20 18 140 2 13 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2310 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1070_0159 :
    rowColumnCheck integerGrams directData pair1070 159 = true :=
  row_decoded_column integerGrams directData pair1070 pair0159 159 pair_query0159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1070 pair0159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1070 pair0159 18 35 2 28 0 0 0 0 0 pair_query1070.permutations pair_query0159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1070 pair0159 1070 159 238 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1070 pair_query0159 holo_map238 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    2 28 35 2 1 12 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1208 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0505 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 28 2 35 236 3 16 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1234 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 2 28 18 236 3 11 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2347 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 2 18 2 1 35 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2373 ordered_query0152
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1402 (by decide +kernel) )) scalar065_10)

theorem coefficient_1070_0410 :
    rowColumnCheck integerGrams directData pair1070 410 = true :=
  row_decoded_column integerGrams directData pair1070 pair0410 410 pair_query0410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1070 pair0410 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1070
    pair0410 18 35 6 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1070.permutations pair_query0410.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1070 pair0410 1070 410 238 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1070 pair_query0410
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 6 29 35 6 2 12 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1212 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 29 6 35 232 3 16 6 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1235 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0294
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 29 18 232 3 12 15 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2351 ordered_query1961
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 6 18 6 2 26 3 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2374 ordered_query0420 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) )) scalar056_06)

theorem coefficient_1070_0525 :
    rowColumnCheck integerGrams directData pair1070 525 = true :=
  row_decoded_column integerGrams directData pair1070 pair0525 525 pair_query0525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1070 pair0525 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1070 pair0525 18 35 8 25 0 0 0 0 0 pair_query1070.permutations pair_query0525.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1070 pair0525 1070 525 238 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1070 pair_query0525 holo_map238 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    8 25 35 206 3 8 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1214 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 25 8 35 32 1 32 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 25 18 32 1 15 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query1693
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 8 18 206 3 17 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2370 ordered_query0554 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_1070_0584 :
    rowColumnCheck integerGrams directData pair1070 584 = true :=
  row_decoded_column integerGrams directData pair1070 pair0584 584 pair_query0584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1070 pair0584 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1070 pair0584 18 35 9 26 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1070.permutations
    pair_query0584.permutations (row_hnum_of_cached_queries integerGrams directData pair1070 pair0584 1070 584 238 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1070
    pair_query0584 holo_map238 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 26 35 198 3 9 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1215 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    26 9 35 40 2 26 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1232 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 26 18 40 2 12 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2354 ordered_query1760 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 26 9 18 198 3 17 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2371 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_01)

theorem coefficient_1070_0638 :
    rowColumnCheck integerGrams directData pair1070 638 = true :=
  row_decoded_column integerGrams directData pair1070 pair0638 638 pair_query0638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1070 pair0638 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1070 pair0638 18 35 10 23 0 0 0 0 0 pair_query1070.permutations pair_query0638.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1070 pair0638 1070 638 238 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1070 pair_query0638 holo_map238 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    10 23 35 70 2 12 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1216 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 23 10 35 168 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1229 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 23 18 168 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2355 ordered_query1559
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 10 18 70 2 25 3 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2368 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )) scalar065_10)

theorem coefficient_1070_0695 :
    rowColumnCheck integerGrams directData pair1070 695 = true :=
  row_decoded_column integerGrams directData pair1070 pair0695 695 pair_query0695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1070 pair0695 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1070
    pair0695 18 35 11 24 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1070.permutations pair_query0695.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1070 pair0695 1070 695 238 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1070 pair_query0695
    holo_map238 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 11 24 35 78 3 9 14 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1217 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    24 11 35 160 2 26 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1230 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 24 18 160 2 12 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2356 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0359 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 24 11 18 78 3 17 4 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2369 ordered_query0755 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0310 (by decide +kernel) )) scalar056_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
