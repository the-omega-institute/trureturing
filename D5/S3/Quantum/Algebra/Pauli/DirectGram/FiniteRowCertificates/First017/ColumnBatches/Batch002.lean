/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First017/ColumnBatches/Batch002.coefficient_1009_1061
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Entries017Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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

theorem coefficient_1009_1061 :
    rowColumnCheck integerGrams directData pair1009 1061 = true :=
  row_decoded_column integerGrams directData pair1009 pair1061 1061 pair_query1061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair1061 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1009 pair1061 17 23 18 26 0 0 0 0 0 pair_query1009.permutations pair_query1061.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1009 pair1061 1009 1061 40 2 10 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1009 pair_query1061 holo_map040 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 17 18 26 23 128 1 34 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1375 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 26 18 23 168 2 26 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1165 ordered_query1229 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0753 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 18 26 17 168 2 20 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1559 ordered_query1759
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 18 17 128 1 5 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1567 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0224 (by decide +kernel) )) scalar065_10)

theorem coefficient_1009_1108 :
    rowColumnCheck integerGrams directData pair1009 1108 = true :=
  row_decoded_column integerGrams directData pair1009 pair1108 1108 pair_query1108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair1108 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1009 pair1108 17 23 19 25 0 0 0 0 0 pair_query1009.permutations pair_query1108.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1009 pair1108 1009 1108 40 2 10 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1009 pair_query1108 holo_map040 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 17 19 25 23 136 1 24 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 25 19 23 160 2 27 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1164 ordered_query1296 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 19 25 17 160 2 20 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1560 ordered_query1692
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 19 17 136 1 5 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1566 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_1009_1851 :
    rowColumnCheck integerGrams directData pair1009 1851 = true :=
  row_decoded_column integerGrams directData pair1009 pair1851 1851 pair_query1851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair1851 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1009 pair1851 17 23 38 46 0 0 0 0 0 pair_query1009.permutations pair_query1851.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1009 pair1851 1009 1851 40 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1009 pair_query1851 holo_map040 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 38 46 23 3 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1177 ordered_query3105 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 46 38 23 43 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1185 ordered_query2569 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 38 46 17 43 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1579 ordered_query3099 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 46 38 17 3 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1587 ordered_query2563
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_1009_2096 :
    rowColumnCheck integerGrams directData pair1009 2096 = true :=
  row_decoded_column integerGrams directData pair1009 pair2096 2096 pair_query2096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair2096 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1009 pair2096 17 23 48 56 0 0 0 0 0 pair_query1009.permutations pair_query2096.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1009 pair2096 1009 2096 40 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1009 pair_query2096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 48 56 23 19 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1187 ordered_query3775 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 56 48 23 59 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1195 ordered_query3239 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 48 56 17 59 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1589 ordered_query3769 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 56 48 17 19 2 8 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1597 ordered_query3233
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_1009_2241 :
    rowColumnCheck integerGrams directData pair1009 2241 = true :=
  row_decoded_column integerGrams directData pair1009 pair2241 2241 pair_query2241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1009 pair2241 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1009 pair2241 17 23 58 66 0 0 0 0 0 pair_query1009.permutations pair_query2241.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1009 pair2241 1009 2241 40 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1009 pair_query2241 holo_map040 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 58 66 23 18 2 2 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1197 ordered_query4445 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 66 58 23 58 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1205 ordered_query3909 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 58 66 17 58 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1599 ordered_query4439
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 66 58 17 18 2 8 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1607 ordered_query3903 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_0030 :
    rowColumnCheck integerGrams directData pair1010 30 = true :=
  row_decoded_column integerGrams directData pair1010 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair0030 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair0030 17 24 0 30 0 0 0 0 0 pair_query1010.permutations pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair0030 1010 30 32 1 11 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    0 30 24 10 2 17 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1139 ordered_query2034 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 30 0 24 42 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1169 ordered_query0024 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 0 30 17 42 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1608 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 30 0 17 10 2 21 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1638 ordered_query0017 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_0097 :
    rowColumnCheck integerGrams directData pair1010 97 = true :=
  row_decoded_column integerGrams directData pair1010 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair0097 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair0097 17 24 1 31 0 0 0 0 0 pair_query1010.permutations pair_query0097.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair0097 1010 97 32 1 11 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query0097 holo_map032 holo_dim1 holo_nums1 entry_holo1_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 31 24 2 1 11 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query2101 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0471 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 31 1 24 34 1 21 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query0091 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0841 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 1 31 17 34 1 11 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1609 ordered_query2094
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 31 1 17 2 1 21 1 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1639 ordered_query0084 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0841 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_0163 :
    rowColumnCheck integerGrams directData pair1010 163 = true :=
  row_decoded_column integerGrams directData pair1010 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair0163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair0163 17 24 2 32 0 0 0 0 0 pair_query1010.permutations pair_query0163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair0163 1010 163 32 1 11 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query0163 holo_map032 holo_dim1 holo_nums1 entry_holo1_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    2 32 24 130 2 19 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1141 ordered_query2168 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 32 2 24 162 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1171 ordered_query0158 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 2 32 17 162 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1610 ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 32 2 17 130 2 23 8 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1640 ordered_query0151
    mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_0228 :
    rowColumnCheck integerGrams directData pair1010 228 = true :=
  row_decoded_column integerGrams directData pair1010 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair0228 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair0228 17 24 3 33 0 0 0 0 0 pair_query1010.permutations pair_query0228.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair0228 1010 228 32 1 11 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query0228 holo_map032 holo_dim1 holo_nums1 entry_holo1_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    3 33 24 138 2 18 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1142 ordered_query2235 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 33 3 24 170 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1172 ordered_query0225 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 3 33 17 170 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1611 ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 33 3 17 138 2 22 9 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1641 ordered_query0218
    mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0625 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_0292 :
    rowColumnCheck integerGrams directData pair1010 292 = true :=
  row_decoded_column integerGrams directData pair1010 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair0292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair0292 17 24 4 34 0 0 0 0 0 pair_query1010.permutations pair_query0292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair0292 1010 292 32 1 11 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query0292 holo_map032 holo_dim1 holo_nums1 entry_holo1_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    4 34 24 14 3 8 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1143 ordered_query2302 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 34 4 24 46 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1173 ordered_query0292 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 4 34 17 46 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1612 ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 34 4 17 14 3 14 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1642 ordered_query0285 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_0535 :
    rowColumnCheck integerGrams directData pair1010 535 = true :=
  row_decoded_column integerGrams directData pair1010 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair0535 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair0535 17 24 8 35 0 0 0 0 0 pair_query1010.permutations pair_query0535.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair0535 1010 535 32 1 11 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query0535 holo_map032 holo_dim1 holo_nums1 entry_holo1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    8 35 24 78 3 8 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1147 ordered_query2369 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 35 8 24 110 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1174 ordered_query0560 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 8 35 17 110 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1616 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 35 8 17 78 3 14 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1643 ordered_query0553 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_0762 :
    rowColumnCheck integerGrams directData pair1010 762 = true :=
  row_decoded_column integerGrams directData pair1010 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair0762 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair0762 17 24 12 36 0 0 0 0 0 pair_query1010.permutations pair_query0762.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair0762 1010 762 32 1 11 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query0762 holo_map032 holo_dim1 holo_nums1 entry_holo1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    12 36 24 74 3 8 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1151 ordered_query2436 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 36 12 24 106 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1175 ordered_query0828 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 12 36 17 106 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1620 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 36 12 17 74 3 14 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1644 ordered_query0821 mixed_map074
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_0959 :
    rowColumnCheck integerGrams directData pair1010 959 = true :=
  row_decoded_column integerGrams directData pair1010 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair0959 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair0959 17 24 16 23 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1010.permutations
    pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair0959 1010 959 32 1 11 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1010 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 23 24 8 1 14 5 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1155 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 23 16 24 40 2 25 24 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1162 ordered_query1096
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 16 23 17 40 2 21 20 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1624 ordered_query1558 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 16 17 8 1 15 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1631
    ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0604 (by decide +kernel) )) scalar065_11)

theorem coefficient_1010_1010 :
    rowColumnCheck integerGrams directData pair1010 1010 = true :=
  row_decoded_column integerGrams directData pair1010 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair1010 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010
    pair1010 17 24 17 24 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1010.permutations pair_query1010.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1010 pair1010 1010 1010 32 1 11 11 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query1010 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 24 24 0 0 17 24 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1156 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24
    17 24 32 1 31 31 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1163 ordered_query1163 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 17 24 17 32 1 21 21 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query1625 ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0861 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 24 17 17 0 0 24 17 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1632 ordered_query1156 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1625 (by decide +kernel) )) scalar065_14)

theorem coefficient_1010_1060 :
    rowColumnCheck integerGrams directData pair1010 1060 = true :=
  row_decoded_column integerGrams directData pair1010 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair1060 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair1060 17 24 18 25 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1010.permutations
    pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair1060 1010 1060 32 1 11 12 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1010
    pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 25 24 128 1 34 25 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1157 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    25 18 24 160 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1164 ordered_query1230 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 18 25 17 160 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1626 ordered_query1692 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 25 18 17 128 1 35 24 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1633 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1424 (by decide +kernel) )) scalar065_13)

theorem coefficient_1010_1109 :
    rowColumnCheck integerGrams directData pair1010 1109 = true :=
  row_decoded_column integerGrams directData pair1010 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair1109 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair1109 17 24 19 26 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1010.permutations
    pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair1109 1010 1109 32 1 11 13 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1010
    pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 26 24 136 1 24 35 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1158 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0995 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    26 19 24 168 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1165 ordered_query1297 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 19 26 17 168 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1627 ordered_query1759 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 26 19 17 136 1 25 34 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1634 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1034 (by decide +kernel) )) scalar065_13)

theorem coefficient_1010_1157 :
    rowColumnCheck integerGrams directData pair1010 1157 = true :=
  row_decoded_column integerGrams directData pair1010 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair1157 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair1157 17 24 20 27 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1010.permutations
    pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair1157 1010 1157 32 1 11 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1010 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 27 24 12 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1159 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 27 20 24 44 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1166 ordered_query1364 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 20 27 17 44 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1628 ordered_query1826 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 27 20 17 12 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1635 ordered_query1357 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1010_1204 :
    rowColumnCheck integerGrams directData pair1010 1204 = true :=
  row_decoded_column integerGrams directData pair1010 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair1204 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair1204 17 24 21 28 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1010.permutations
    pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair1204 1010 1204 32 1 11 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1010 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 28 24 76 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1160 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 28 21 24 108 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1167 ordered_query1431 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 21 28 17 108 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1629 ordered_query1893 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 28 21 17 76 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1636 ordered_query1424 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1010_1250 :
    rowColumnCheck integerGrams directData pair1010 1250 = true :=
  row_decoded_column integerGrams directData pair1010 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair1250 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair1250 17 24 22 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1010.permutations
    pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair1250 1010 1250 32 1 11 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1010 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 29 24 72 2 2 12 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1161 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 29 22 24 104 3 16 17 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1168 ordered_query1498 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 22 29 17 104 3 14 15 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1630 ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 24 29 22 17 72 2 3 11 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1637 ordered_query1491 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0095 (by decide +kernel) )) scalar065_12)

theorem coefficient_1010_1822 :
    rowColumnCheck integerGrams directData pair1010 1822 = true :=
  row_decoded_column integerGrams directData pair1010 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair1822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair1822 17 24 37 46 0 0 0 0 0 pair_query1010.permutations pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair1822 1010 1822 32 1 11 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 37 46 24 11 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1176 ordered_query3106 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 46 37 24 43 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1185 ordered_query2503 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 37 46 17 43 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1645 ordered_query3099 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 46 37 17 11 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1654 ordered_query2496 mixed_map011
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_2003 :
    rowColumnCheck integerGrams directData pair1010 2003 = true :=
  row_decoded_column integerGrams directData pair1010 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair2003 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair2003 17 24 44 45 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1010.permutations
    pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair2003 1010 2003 32 1 11 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1010 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 44 45 24 9 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1183 ordered_query3039 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 45 44 24 41 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1184 ordered_query2972
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 44 45 17 41 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1652 ordered_query3032 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 45 44 17 9 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1653
    ordered_query2965 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1010_2077 :
    rowColumnCheck integerGrams directData pair1010 2077 = true :=
  row_decoded_column integerGrams directData pair1010 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair2077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair2077 17 24 47 56 0 0 0 0 0 pair_query1010.permutations pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair2077 1010 2077 32 1 11 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 47 56 24 27 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1186 ordered_query3776 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 56 47 24 59 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1195 ordered_query3173 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 47 56 17 59 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1655 ordered_query3769 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 56 47 17 27 3 5 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1664 ordered_query3166 mixed_map027
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_2188 :
    rowColumnCheck integerGrams directData pair1010 2188 = true :=
  row_decoded_column integerGrams directData pair1010 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair2188 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair2188 17 24 54 55 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1010.permutations
    pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair2188 1010 2188 32 1 11 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1010 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 54 55 24 25 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1193 ordered_query3709 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 55 54 24 57 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1194 ordered_query3642
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 54 55 17 57 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1662 ordered_query3702 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 55 54 17 25 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1663
    ordered_query3635 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1010_2232 :
    rowColumnCheck integerGrams directData pair1010 2232 = true :=
  row_decoded_column integerGrams directData pair1010 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair2232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1010 pair2232 17 24 57 66 0 0 0 0 0 pair_query1010.permutations pair_query2232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1010 pair2232 1010 2232 32 1 11 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1010 pair_query2232 holo_map032 holo_dim1 holo_nums1 entry_holo1_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 57 66 24 26 3 2 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1196 ordered_query4446 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 66 57 24 58 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1205 ordered_query3843 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 57 66 17 58 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1665 ordered_query4439
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 66 57 17 26 3 5 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1674 ordered_query3836 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1010_2273 :
    rowColumnCheck integerGrams directData pair1010 2273 = true :=
  row_decoded_column integerGrams directData pair1010 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1010 pair2273 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1010 pair2273 17 24 64 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1010.permutations
    pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData pair1010 pair2273 1010 2273 32 1 11 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1010 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 64 65 24 24 2 5 15 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1203 ordered_query4379 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 65 64 24 56 3 6 13 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1204 ordered_query4312
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 64 65 17 56 3 5 12 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1672 ordered_query4372 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 65 64 17 24 2 6 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1673
    ordered_query4305 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0182 (by decide +kernel) )) scalar065_12)

theorem coefficient_1011_0033 :
    rowColumnCheck integerGrams directData pair1011 33 = true :=
  row_decoded_column integerGrams directData pair1011 pair0033 33 pair_query0033.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair0033 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1011
    pair0033 17 25 0 33 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1011.permutations pair_query0033.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1011 pair0033 1011 33 160 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1011 pair_query0033 holo_map160 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 33 25 10 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1139
    ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 33 0 25 170 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1172 ordered_query0025 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 0 33 17 170 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1675 ordered_query2228
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 33 0 17 10 2 22 0 28 1 1 12875701554952160401888931520
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1708 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616 (by decide +kernel) )) scalar056_04)

theorem coefficient_1011_0098 :
    rowColumnCheck integerGrams directData pair1011 98 = true :=
  row_decoded_column integerGrams directData pair1011 pair0098 98 pair_query0098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair0098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1011 pair0098 17 25 1 32 0 0 0 0 0 pair_query1011.permutations pair_query0098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1011 pair0098 1011 98 160 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1011 pair_query0098 holo_map160 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 32 25 2 1 11 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0472 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 32 1 25 162 2 23 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1171 ordered_query0092 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 1 32 17 162 2 18 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1676 ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 1 17 2 1 22 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1707 ordered_query0084
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0881 (by decide +kernel) )) scalar065_10)

theorem coefficient_1011_0162 :
    rowColumnCheck integerGrams directData pair1011 162 = true :=
  row_decoded_column integerGrams directData pair1011 pair0162 162 pair_query0162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair0162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1011 pair0162 17 25 2 31 0 0 0 0 0 pair_query1011.permutations pair_query0162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1011 pair0162 1011 162 160 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1011 pair_query0162 holo_map160 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 2 31 25 130 2 19 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1141 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 31 2 25 34 1 21 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query0159 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0842 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 31 17 34 1 12 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1677 ordered_query2094
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0511 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 2 17 130 2 22 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1706 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1011_0225 :
    rowColumnCheck integerGrams directData pair1011 225 = true :=
  row_decoded_column integerGrams directData pair1011 pair0225 225 pair_query0225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair0225 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1011 pair0225 17 25 3 30 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1011.permutations
    pair_query0225.permutations (row_hnum_of_cached_queries integerGrams directData pair1011 pair0225 1011 225 160 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1011
    pair_query0225 holo_map160 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 3 30 25 138 2 18 24 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query1142 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    30 3 25 42 2 21 9 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1169 ordered_query0226 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 3 30 17 42 2 18 24 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1678
    ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 30 3 17 138 2 21 9 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1705 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) )) scalar056_12)

theorem coefficient_1011_0475 :
    rowColumnCheck integerGrams directData pair1011 475 = true :=
  row_decoded_column integerGrams directData pair1011 pair0475 475 pair_query0475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair0475 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1011 pair0475 17 25 7 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1011.permutations
    pair_query0475.permutations (row_hnum_of_cached_queries integerGrams directData pair1011 pair0475 1011 475 160 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1011
    pair_query0475 holo_map160 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 7 34 25 142 3 9 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1146 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    34 7 25 46 3 14 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1173 ordered_query0494 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 7 34 17 46 3 9 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1682
    ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 34 7 17 142 3 14 4 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1709 ordered_query0486 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0256
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1011_0706 :
    rowColumnCheck integerGrams directData pair1011 706 = true :=
  row_decoded_column integerGrams directData pair1011 pair0706 706 pair_query0706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair0706 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1011 pair0706 17 25 11 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1011.permutations
    pair_query0706.permutations (row_hnum_of_cached_queries integerGrams directData pair1011 pair0706 1011 706 160 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1011
    pair_query0706 holo_map160 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 35 25 206 3 9 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1150 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    35 11 25 110 3 14 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1174 ordered_query0762 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 11 35 17 110 3 9 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1686
    ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 11 17 206 3 14 4 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1710 ordered_query0754 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0256
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1011_0921 :
    rowColumnCheck integerGrams directData pair1011 921 = true :=
  row_decoded_column integerGrams directData pair1011 pair0921 921 pair_query0921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair0921 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1011 pair0921 17 25 15 36 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1011.permutations
    pair_query0921.permutations (row_hnum_of_cached_queries integerGrams directData pair1011 pair0921 1011 921 160 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1011
    pair_query0921 holo_map160 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 36 25 202 3 9 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1154 ordered_query2437 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    36 15 25 106 3 14 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1175 ordered_query1030 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 15 36 17 106 3 9 17 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1690
    ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 36 15 17 202 3 14 4 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1711 ordered_query1022 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0256
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1011_0962 :
    rowColumnCheck integerGrams directData pair1011 962 = true :=
  row_decoded_column integerGrams directData pair1011 pair0962 962 pair_query0962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair0962 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1011 pair0962 17 25 16 26 0 0 0 0 0 pair_query1011.permutations pair_query0962.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1011 pair0962 1011 962 160 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1011 pair_query0962 holo_map160 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 16 26 25 8 1 14 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 26 16 25 168 2 26 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1165 ordered_query1097 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 16 26 17 168 2 21 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1691 ordered_query1759
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 16 17 8 1 25 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1701 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1004 (by decide +kernel) )) scalar065_10)

theorem coefficient_1011_1011 :
    rowColumnCheck integerGrams directData pair1011 1011 = true :=
  row_decoded_column integerGrams directData pair1011 pair1011 1011 pair_query1011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair1011 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1011
    pair1011 17 25 17 25 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1011.permutations pair_query1011.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1011 pair1011 1011 1011 160 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1011 pair_query1011 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 25 25 0 0 17 25 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1156 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 25
    17 25 160 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1164 ordered_query1164 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 17 25 17 160 2 22 22 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query1692 ordered_query1692 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 25 17 17 0 0 25 17 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1700 ordered_query1156 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1692 (by decide +kernel) )) scalar056_15)

theorem coefficient_1011_1059 :
    rowColumnCheck integerGrams directData pair1011 1059 = true :=
  row_decoded_column integerGrams directData pair1011 pair1059 1059 pair_query1059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair1059 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1011 pair1059 17 25 18 24 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1011.permutations
    pair_query1059.permutations (row_hnum_of_cached_queries integerGrams directData pair1011 pair1059 1011 1059 160 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1011
    pair_query1059 holo_map160 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 24 25 128 1 34 35 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1157 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1395 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 24 18 25 32 1 31 32 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1163 ordered_query1231
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 24 17 32 1 22 21 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1693 ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0901 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 18 17 128 1 25 24 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1699
    ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1024 (by decide +kernel) )) scalar056_11)

theorem coefficient_1011_1106 :
    rowColumnCheck integerGrams directData pair1011 1106 = true :=
  row_decoded_column integerGrams directData pair1011 pair1106 1106 pair_query1106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair1106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1011 pair1106 17 25 19 23 0 0 0 0 0 pair_query1011.permutations pair_query1106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1011 pair1106 1011 1106 160 2 12 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1011 pair_query1106 holo_map160 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 19 23 25 136 1 24 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0965 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 23 19 25 40 2 25 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1162 ordered_query1298 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 19 23 17 40 2 22 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1694 ordered_query1558
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 19 17 136 1 15 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1698 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_1011_1906 :
    rowColumnCheck integerGrams directData pair1011 1906 = true :=
  row_decoded_column integerGrams directData pair1011 pair1906 1906 pair_query1906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair1906 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1011 pair1906 17 25 40 46 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1011.permutations
    pair_query1906.permutations (row_hnum_of_cached_queries integerGrams directData pair1011 pair1906 1011 1906 160 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1011
    pair_query1906 holo_map160 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 40 46 25 139 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1179 ordered_query3107 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    46 40 25 43 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1185 ordered_query2705 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 40 46 17 43 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1715
    ordered_query3099 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 46 40 17 139 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1721 ordered_query2697 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1011_2131 :
    rowColumnCheck integerGrams directData pair1011 2131 = true :=
  row_decoded_column integerGrams directData pair1011 pair2131 2131 pair_query2131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair2131 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1011 pair2131 17 25 50 56 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1011.permutations
    pair_query2131.permutations (row_hnum_of_cached_queries integerGrams directData pair1011 pair2131 1011 2131 160 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1011
    pair_query2131 holo_map160 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 50 56 25 155 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1189 ordered_query3777 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    56 50 25 59 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1195 ordered_query3375 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 50 56 17 59 3 3 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1725
    ordered_query3769 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 56 50 17 155 3 5 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1731 ordered_query3367 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1011_2256 :
    rowColumnCheck integerGrams directData pair1011 2256 = true :=
  row_decoded_column integerGrams directData pair1011 pair2256 2256 pair_query2256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1011 pair2256 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1011 pair2256 17 25 60 66 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1011.permutations
    pair_query2256.permutations (row_hnum_of_cached_queries integerGrams directData pair1011 pair2256 1011 2256 160 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1011
    pair_query2256 holo_map160 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 60 66 25 154 3 3 13 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1199 ordered_query4447 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 17 66 60 25 58 3 5 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1205 ordered_query4045 First066Data.first066_mixed_map058
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 60 66 17 58 3 3 13 18 1 (-1) 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1735 ordered_query4439 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 25 66 60 17 154 3 5 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1741 ordered_query4037
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100 (by decide +kernel) )) scalar063_02)

theorem coefficient_1012_0032 :
    rowColumnCheck integerGrams directData pair1012 32 = true :=
  row_decoded_column integerGrams directData pair1012 pair0032 32 pair_query0032.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair0032 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1012 pair0032 17 26 0 32 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1012.permutations
    pair_query0032.permutations (row_hnum_of_cached_queries integerGrams directData pair1012 pair0032 1012 32 168 2 13 0 14 1 1 (-43959003320686355992444273920) (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1012
    pair_query0032 holo_map168 holo_dim2 holo_nums2 entry_holo2_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 0 32 26 10 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1139 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    32 0 26 162 2 23 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1171 ordered_query0026 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0644 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 0 32 17 162 2 17 26 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1742
    ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 0 17 10 2 23 0 28 1 1
    (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1774 ordered_query0017 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644
    (by decide +kernel) )) scalar056_10)

theorem coefficient_1012_0099 :
    rowColumnCheck integerGrams directData pair1012 99 = true :=
  row_decoded_column integerGrams directData pair1012 pair0099 99 pair_query0099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair0099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012 pair0099 17 26 1 33 0 0 0 0 0 pair_query1012.permutations pair_query0099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1012 pair0099 1012 99 168 2 13 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query0099 holo_map168 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 33 26 2 1 11 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0473 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 33 1 26 170 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1172 ordered_query0093 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 1 33 17 170 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1743 ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 1 17 2 1 23 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1775 ordered_query0084
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0921 (by decide +kernel) )) scalar065_10)

theorem coefficient_1012_0161 :
    rowColumnCheck integerGrams directData pair1012 161 = true :=
  row_decoded_column integerGrams directData pair1012 pair0161 161 pair_query0161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair0161 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012
    pair0161 17 26 2 30 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1012.permutations pair_query0161.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1012 pair0161 1012 161 168 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1012 pair_query0161 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 2 30 26 130 2 19 24 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1141 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 30 2 26 42 2 21 8 28 (-1)
    1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1169 ordered_query0160 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 2 30 17 42 2 19 24 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1744 ordered_query2027
    mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 2 17 130 2 21 8 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1772 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) )) scalar056_00)

theorem coefficient_1012_0226 :
    rowColumnCheck integerGrams directData pair1012 226 = true :=
  row_decoded_column integerGrams directData pair1012 pair0226 226 pair_query0226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair0226 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012 pair0226 17 26 3 31 0 0 0 0 0 pair_query1012.permutations pair_query0226.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1012 pair0226 1012 226 168 2 13 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query0226 holo_map168 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 3 31 26 138 2 18 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1142 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 31 3 26 34 1 21 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query0227 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0843 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 31 17 34 1 13 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1745 ordered_query2094
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 31 3 17 138 2 23 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1773 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) )) scalar065_10)

theorem coefficient_1012_0415 :
    rowColumnCheck integerGrams directData pair1012 415 = true :=
  row_decoded_column integerGrams directData pair1012 pair0415 415 pair_query0415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair0415 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012
    pair0415 17 26 6 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1012.permutations pair_query0415.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1012 pair0415 1012 415 168 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query0415 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 34 26 134 3 10 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1145 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 34 6 26 46 3 14 3 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1173 ordered_query0428 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 6 34 17 46 3 10 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1748 ordered_query2295
    mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 6 17 134 3 14 3 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1776 ordered_query0419 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) )) scalar063_01)

theorem coefficient_1012_0650 :
    rowColumnCheck integerGrams directData pair1012 650 = true :=
  row_decoded_column integerGrams directData pair1012 pair0650 650 pair_query0650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair0650 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012
    pair0650 17 26 10 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1012.permutations pair_query0650.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1012 pair0650 1012 650 168 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query0650 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 35 26 198 3 10 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1149 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 35 10 26 110 3 14 3 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1174 ordered_query0696 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 10 35 17 110 3 10 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1752 ordered_query2362
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 10 17 198 3 14 3 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1777 ordered_query0687 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1012_0869 :
    rowColumnCheck integerGrams directData pair1012 869 = true :=
  row_decoded_column integerGrams directData pair1012 pair0869 869 pair_query0869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair0869 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012
    pair0869 17 26 14 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1012.permutations pair_query0869.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1012 pair0869 1012 869 168 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query0869 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 14 36 26 194 3 10 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1153 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 36 14 26 106 3 14 3 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1175 ordered_query0964 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 14 36 17 106 3 10 17 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1756 ordered_query2429
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 14 17 194 3 14 3 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1778 ordered_query0955 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1012_0961 :
    rowColumnCheck integerGrams directData pair1012 961 = true :=
  row_decoded_column integerGrams directData pair1012 pair0961 961 pair_query0961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair0961 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012 pair0961 17 26 16 25 0 0 0 0 0 pair_query1012.permutations pair_query0961.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1012 pair0961 1012 961 168 2 13 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query0961 holo_map168 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 16 25 26 8 1 14 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0585 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 25 16 26 160 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1164 ordered_query1098 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 16 25 17 160 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1758 ordered_query1692
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 16 17 8 1 35 4 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1767 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1404 (by decide +kernel) )) scalar065_10)

theorem coefficient_1012_1012 :
    rowColumnCheck integerGrams directData pair1012 1012 = true :=
  row_decoded_column integerGrams directData pair1012 pair1012 1012 pair_query1012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair1012 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012
    pair1012 17 26 17 26 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1012.permutations pair_query1012.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1012 pair1012 1012 1012 168 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query1012 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 26 26 0 0 17 26 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1156 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 26
    17 26 168 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1165 ordered_query1165 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 17 26 17 168 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210
    IntegerQuarticData.mixed2 ordered_query1759 ordered_query1759 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 26 17 17 0 0 26 17 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1768 ordered_query1156 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1759 (by decide +kernel) )) scalar056_15)

theorem coefficient_1012_1058 :
    rowColumnCheck integerGrams directData pair1012 1058 = true :=
  row_decoded_column integerGrams directData pair1012 pair1058 1058 pair_query1058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair1058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012 pair1058 17 26 18 23 0 0 0 0 0 pair_query1012.permutations pair_query1058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1012 pair1058 1012 1058 168 2 13 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query1058 holo_map168 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    17 18 23 26 128 1 34 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1365 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 23 18 26 40 2 25 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1162 ordered_query1232 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 18 23 17 40 2 23 20 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1760 ordered_query1558
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 18 17 128 1 15 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query1765 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1012_1107 :
    rowColumnCheck integerGrams directData pair1012 1107 = true :=
  row_decoded_column integerGrams directData pair1012 pair1107 1107 pair_query1107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair1107 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1012 pair1107 17 26 19 24 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1012.permutations
    pair_query1107.permutations (row_hnum_of_cached_queries integerGrams directData pair1012 pair1107 1012 1107 168 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1012
    pair_query1107 holo_map168 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 24 26 136 1 24 25 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1158 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0985 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 24 19 26 32 1 31 33 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1163 ordered_query1299
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 24 17 32 1 23 21 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1761 ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0941 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 19 17 136 1 35 34 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1766
    ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1434 (by decide +kernel) )) scalar056_11)

theorem coefficient_1012_1879 :
    rowColumnCheck integerGrams directData pair1012 1879 = true :=
  row_decoded_column integerGrams directData pair1012 pair1879 1879 pair_query1879.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair1879 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012
    pair1879 17 26 39 46 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1012.permutations pair_query1879.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1012 pair1879 1012 1879 168 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query1879 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 39 46 26 131 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1178 ordered_query3108 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 46 39 26 43 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1185 ordered_query2639 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 39 46 17 43 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1781 ordered_query3099
    mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 46 39 17 131 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1788 ordered_query2630 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1012_2114 :
    rowColumnCheck integerGrams directData pair1012 2114 = true :=
  row_decoded_column integerGrams directData pair1012 pair2114 2114 pair_query2114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair2114 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012
    pair2114 17 26 49 56 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1012.permutations pair_query2114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1012 pair2114 1012 2114 168 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query2114 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 49 56 26 147 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1188 ordered_query3778 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 56 49 26 59 3 5 9 18 (-1)
    1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1195 ordered_query3309 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 49 56 17 59 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1791 ordered_query3769
    mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 56 49 17 147 3 5 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1798 ordered_query3300 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1012_2249 :
    rowColumnCheck integerGrams directData pair1012 2249 = true :=
  row_decoded_column integerGrams directData pair1012 pair2249 2249 pair_query2249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1012 pair2249 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1012
    pair2249 17 26 59 66 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1012.permutations pair_query2249.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1012 pair2249 1012 2249 168 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1012 pair_query2249 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 59 66 26 146 3 4 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1198 ordered_query4448 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 66
    59 26 58 3 5 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1205 ordered_query3979 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 59 66 17 58 3 4 13 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query1801 ordered_query4439 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 26 66 59 17 146 3 5 9 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1808 ordered_query3970 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) )) scalar063_01)

theorem coefficient_1013_0100 :
    rowColumnCheck integerGrams directData pair1013 100 = true :=
  row_decoded_column integerGrams directData pair1013 pair0100 100 pair_query0100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair0100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1013 pair0100 17 27 1 34 0 0 0 0 0 pair_query1013.permutations pair_query0100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1013 pair0100 1013 100 44 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1013 pair_query0100 holo_map044 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 1
    34 27 2 1 11 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0474 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 34 1 27 46 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1173 ordered_query0094 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 1 34 17 46 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1810 ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 1 17 2 1 24 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1843 ordered_query0084
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0961 (by decide +kernel) )) scalar065_10)

theorem coefficient_1013_0289 :
    rowColumnCheck integerGrams directData pair1013 289 = true :=
  row_decoded_column integerGrams directData pair1013 pair0289 289 pair_query0289.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair0289 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1013 pair0289 17 27 4 31 0 0 0 0 0 pair_query1013.permutations pair_query0289.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1013 pair0289 1013 289 44 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1013 pair_query0289 holo_map044 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 4
    31 27 14 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1143 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 17 31 4 27 34 1 21 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0844 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 31 17 34 1 14 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1813 ordered_query2094 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 31 4 17 14 3 15 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1840
    ordered_query0285 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1013_0350 :
    rowColumnCheck integerGrams directData pair1013 350 = true :=
  row_decoded_column integerGrams directData pair1013 pair0350 350 pair_query0350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair0350 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1013 pair0350 17 27 5 30 0 0 0 0 0 pair_query1013.permutations pair_query0350.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1013 pair0350 1013 350 44 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1013 pair_query0350 holo_map044 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 5
    30 27 6 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1144 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 17 30 5 27 42 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1169 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 30 17 42 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1814 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 5 17 6 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1839 ordered_query0352 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_1013_0414 :
    rowColumnCheck integerGrams directData pair1013 414 = true :=
  row_decoded_column integerGrams directData pair1013 pair0414 414 pair_query0414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair0414 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1013 pair0414 17 27 6 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1013.permutations
    pair_query0414.permutations (row_hnum_of_cached_queries integerGrams directData pair1013 pair0414 1013 414 44 3 8 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1013
    pair_query0414 holo_map044 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 33 27 134 3 10 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1145 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    33 6 27 170 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1172 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 33 17 170 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1815
    ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 6 17 134 3 15 3 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1842 ordered_query0419 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1013_0473 :
    rowColumnCheck integerGrams directData pair1013 473 = true :=
  row_decoded_column integerGrams directData pair1013 pair0473 473 pair_query0473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair0473 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1013
    pair0473 17 27 7 32 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1013.permutations pair_query0473.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1013 pair0473 1013 473 44 3 8 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1013 pair_query0473 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 7 32 27 142 3 9 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1146 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 32 7 27 162 2 23 2 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1171 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 32 17 162 2 11 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1816 ordered_query2161 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 7 17 142 3 15 4 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1841 ordered_query0486 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) )) scalar056_05)

theorem coefficient_1013_0594 :
    rowColumnCheck integerGrams directData pair1013 594 = true :=
  row_decoded_column integerGrams directData pair1013 pair0594 594 pair_query0594.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair0594 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1013
    pair0594 17 27 9 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1013.permutations pair_query0594.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1013 pair0594 1013 594 44 3 8 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1013 pair_query0594 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 9 36 27 70 2 11 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1148 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 36 9 27 106 3 14 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1175 ordered_query0630 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 9 36 17 106 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1818 ordered_query2429
    mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 36 9 17 70 2 22 2 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1845 ordered_query0620 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0618 (by decide +kernel) )) scalar056_06)

theorem coefficient_1013_0815 :
    rowColumnCheck integerGrams directData pair1013 815 = true :=
  row_decoded_column integerGrams directData pair1013 pair0815 815 pair_query0815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair0815 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1013 pair0815 17 27 13 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1013.permutations
    pair_query0815.permutations (row_hnum_of_cached_queries integerGrams directData pair1013 pair0815 1013 815 44 3 8 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1013
    pair_query0815 holo_map044 holo_dim3 holo_nums3 entry_holo3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 13 35 27 66 2 11 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1152 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    35 13 27 110 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1174 ordered_query0898 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 13 35 17 110 3 12 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1822 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    35 13 17 66 2 23 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1844 ordered_query0888 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0646 (by decide +kernel) )) scalar056_02)

theorem coefficient_1013_1013 :
    rowColumnCheck integerGrams directData pair1013 1013 = true :=
  row_decoded_column integerGrams directData pair1013 pair1013 1013 pair_query1013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair1013 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1013
    pair1013 17 27 17 27 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1013.permutations pair_query1013.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1013 pair1013 1013 1013 44 3 8 8 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1013 pair_query1013 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 27 27 0 0 17 27 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1156 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 27
    17 27 44 3 16 16 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1166 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 17 27 17 44 3 15 15 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1826
    ordered_query1826 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 17 17 0 0 27 17 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1836 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1826 (by decide +kernel) )) scalar056_13)

theorem coefficient_1013_1154 :
    rowColumnCheck integerGrams directData pair1013 1154 = true :=
  row_decoded_column integerGrams directData pair1013 pair1154 1154 pair_query1154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1013 pair1154 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1013
    pair1154 17 27 20 24 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1013.permutations pair_query1154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1013 pair1154 1013 1154 44 3 8 7 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1013 pair_query1154
    holo_map044 holo_dim3 holo_nums3 entry_holo3_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 24 27 12 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query1159 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24 20 27 32 1 31 34 40
    (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1163 ordered_query1367 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 24 17 32 1 24 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1829
    ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0981 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 20 17 12 2 12 11
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1833 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347
    (by decide +kernel) )) scalar056_07)

theorem coefficient_1014_0101 :
    rowColumnCheck integerGrams directData pair1014 101 = true :=
  row_decoded_column integerGrams directData pair1014 pair0101 101 pair_query0101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair0101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1014 pair0101 17 28 1 35 0 0 0 0 0 pair_query1014.permutations pair_query0101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1014 pair0101 1014 101 108 3 8 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1014 pair_query0101 holo_map108 holo_dim3 holo_nums3 entry_holo3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    1 35 28 2 1 11 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1140 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0475 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 35 1 28 110 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1174 ordered_query0095 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 1 35 17 110 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1877 ordered_query2362 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 1 17 2 1 25 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query0084
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1001 (by decide +kernel) )) scalar065_10)

theorem coefficient_1014_0356 :
    rowColumnCheck integerGrams directData pair1014 356 = true :=
  row_decoded_column integerGrams directData pair1014 pair0356 356 pair_query0356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair0356 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1014 pair0356 17 28 5 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1014.permutations
    pair_query0356.permutations (row_hnum_of_cached_queries integerGrams directData pair1014 pair0356 1014 356 108 3 8 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1014
    pair_query0356 holo_map108 holo_dim3 holo_nums3 entry_holo3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 5 36 28 6 2 11 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1144 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    36 5 28 106 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1175 ordered_query0363 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 5 36 17 106 3 12 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1881 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    36 5 17 6 2 22 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1912 ordered_query0352 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0618 (by decide +kernel) )) scalar056_02)

theorem coefficient_1014_0531 :
    rowColumnCheck integerGrams directData pair1014 531 = true :=
  row_decoded_column integerGrams directData pair1014 pair0531 531 pair_query0531.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair0531 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1014 pair0531 17 28 8 31 0 0 0 0 0 pair_query1014.permutations pair_query0531.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1014 pair0531 1014 531 108 3 8 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1014 pair_query0531 holo_map108 holo_dim3 holo_nums3 entry_holo3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    8 31 28 78 3 8 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1147 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 31 8 28 34 1 21 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0845 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 31 17 34 1 15 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1884 ordered_query2094
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31 8 17 78 3 15 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1907 ordered_query0553 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0271 (by decide +kernel) )) scalar065_10)

theorem coefficient_1014_0588 :
    rowColumnCheck integerGrams directData pair1014 588 = true :=
  row_decoded_column integerGrams directData pair1014 pair0588 588 pair_query0588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair0588 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1014 pair0588 17 28 9 30 0 0 0 0 0 pair_query1014.permutations pair_query0588.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1014 pair0588 1014 588 108 3 8 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1014 pair_query0588 holo_map108 holo_dim3 holo_nums3 entry_holo3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    9 30 28 70 2 11 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1148 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 17 30 9 28 42 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1169 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 30 17 42 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1885 ordered_query2027 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 9 17 70 2 21 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1906 ordered_query0620 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_1014_0648 :
    rowColumnCheck integerGrams directData pair1014 648 = true :=
  row_decoded_column integerGrams directData pair1014 pair0648 648 pair_query0648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair0648 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1014 pair0648 17 28 10 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1014.permutations
    pair_query0648.permutations (row_hnum_of_cached_queries integerGrams directData pair1014 pair0648 1014 648 108 3 8 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1014
    pair_query0648 holo_map108 holo_dim3 holo_nums3 entry_holo3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 33 28 198 3 10 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1149 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    33 10 28 170 2 22 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1172 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0619 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 33 17 170 2 12 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1886
    ordered_query2228 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 10 17 198 3 15 3 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1909 ordered_query0687 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1014_0703 :
    rowColumnCheck integerGrams directData pair1014 703 = true :=
  row_decoded_column integerGrams directData pair1014 pair0703 703 pair_query0703.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1014 pair0703 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1014
    pair0703 17 28 11 32 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1014.permutations pair_query0703.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1014 pair0703 1014 703 108 3 8 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1014 pair_query0703 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 11 32 28 206 3 9 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1150 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 32 11 28 162 2 23 3 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1171 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 32 17 162 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1887 ordered_query2161
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 11 17 206 3 15 4 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1908 ordered_query0754 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0274
    (by decide +kernel) )) scalar056_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
