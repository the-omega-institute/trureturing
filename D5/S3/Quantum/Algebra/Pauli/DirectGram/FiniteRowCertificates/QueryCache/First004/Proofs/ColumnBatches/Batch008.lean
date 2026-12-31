/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch008.coefficient_0300_0872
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0300_0872 :
    rowColumnCheck integerGrams directData pair0300 872 = true :=
  row_decoded_column integerGrams directData pair0300 pair0872 872 pair_query0872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0872 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair0872 4 42 14 39 0 0 0 0 0 pair_query0300.permutations pair_query0872.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair0872 300 872 65 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0872 holo_map065 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14
    39 42 204 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 39 14 42 141 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query0980 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 14 39 4 141 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2828 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 14 4 204 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0942
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_0925 :
    rowColumnCheck integerGrams directData pair0300 925 = true :=
  row_decoded_column integerGrams directData pair0300 pair0925 925 pair_query0925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0925 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair0925 4 42 15 40 0 0 0 0 0 pair_query0300.permutations pair_query0925.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair0925 300 925 65 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0925 holo_map065 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15
    40 42 196 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 40 15 42 133 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query1047 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 15 40 4 133 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2829 ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 15 4 196 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2854 ordered_query1009
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_1265 :
    rowColumnCheck integerGrams directData pair0300 1265 = true :=
  row_decoded_column integerGrams directData pair0300 pair1265 1265 pair_query1265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair1265 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair1265 4 42 22 44 0 0 0 0 0 pair_query0300.permutations pair_query1265.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair1265 300 1265 65 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query1265 holo_map065 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    22 44 42 70 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 44 22 42 7 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query1516 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 22 44 4 7 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2836 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 22 4 70 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2858 ordered_query1478 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_1553 :
    rowColumnCheck integerGrams directData pair0300 1553 = true :=
  row_decoded_column integerGrams directData pair0300 pair1553 1553 pair_query1553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair1553 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair1553 4 42 29 45 0 0 0 0 0 pair_query0300.permutations pair_query1553.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair1553 300 1553 65 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query1553 holo_map065 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    29 45 42 102 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 45 29 42 39 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query1985 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 29 45 4 39 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2843 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 29 4 102 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2859 ordered_query1947 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_1792 :
    rowColumnCheck integerGrams directData pair0300 1792 = true :=
  row_decoded_column integerGrams directData pair0300 pair1792 1792 pair_query1792.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair1792 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair1792 4 42 36 46 0 0 0 0 0 pair_query0300.permutations pair_query1792.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair1792 300 1792 65 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query1792 holo_map065 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    36 46 42 100 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 46 36 42 37 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query2454 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 36 46 4 37 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2850 ordered_query3086
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 46 36 4 100 2 5 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2860 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_2084 :
    rowColumnCheck integerGrams directData pair0300 2084 = true :=
  row_decoded_column integerGrams directData pair0300 pair2084 2084 pair_query2084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair2084 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300
    pair2084 4 42 47 63 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0300.permutations pair_query2084.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0300 pair2084 300 2084 65 2 9 10 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0300 pair_query2084 holo_map065
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 63 42 21 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0315 ordered_query4263 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 63 47 42 84 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0331 ordered_query3191 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 47 63 4 84 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2861
    ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 63 47 4 21 2 22 10 28
    (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2877 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0300_2153 :
    rowColumnCheck integerGrams directData pair0300 2153 = true :=
  row_decoded_column integerGrams directData pair0300 pair2153 2153 pair_query2153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair2153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair2153 4 42 51 62 0 0 0 0 0 pair_query0300.permutations pair_query2153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair2153 300 2153 65 2 9 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query2153 holo_map065 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 51 62 42 17 1 4 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query4196 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0195 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 62 51 42 80 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query3459 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 51 62 4 80 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2865 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 62 51 4 17 1 25 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2876 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1014 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_2167 :
    rowColumnCheck integerGrams directData pair0300 2167 = true :=
  row_decoded_column integerGrams directData pair0300 pair2167 2167 pair_query2167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair2167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0300 pair2167 4 42 52 61 0 0 0 0 0 pair_query0300.permutations pair_query2167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0300 pair2167 300 2167 65 2 9 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0300 pair_query2167 holo_map065 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 52 61 42 81 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query4129 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 52 42 16 1 4 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 52 61 4 16 1 35 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2866 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 61 52 4 81 2 22 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2875 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0300_2177 :
    rowColumnCheck integerGrams directData pair0300 2177 = true :=
  row_decoded_column integerGrams directData pair0300 pair2177 2177 pair_query2177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair2177 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0300 pair2177 4 42 53 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0300.permutations
    pair_query2177.permutations (row_hnum_of_cached_queries integerGrams directData pair0300 pair2177 300 2177 65 2 9 11 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0300
    pair_query2177 holo_map065 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 53 57 42 85 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0321 ordered_query3861 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 57 53 42 20 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0325 ordered_query3593
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 53 57 4 20 2 26 10 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2867 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 53 4 85 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2871
    ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0301_0042 :
    rowColumnCheck integerGrams directData pair0301 42 = true :=
  row_decoded_column integerGrams directData pair0301 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0042 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair0042 4 43 0 42 0 0 0 0 0 pair_query0301.permutations pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair0042 301 42 69 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    42 43 4 1 10 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0427 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 42 0 43 65 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 0 42 4 65 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2881 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 0 4 4 1 37 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2923 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1480 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_0301 :
    rowColumnCheck integerGrams directData pair0301 301 = true :=
  row_decoded_column integerGrams directData pair0301 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0301 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0301 pair0301 4 43 4 43 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0301.permutations
    pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData pair0301 pair0301 301 301 69 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0301
    pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 43 43 0 0 4 43 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0311 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 43 4 43 69 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0311 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 43 4 69 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2885 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    43 4 4 0 0 43 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2924 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2885 (by decide +kernel) )) scalar047_03)

theorem coefficient_0301_0537 :
    rowColumnCheck integerGrams directData pair0301 537 = true :=
  row_decoded_column integerGrams directData pair0301 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0537 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair0537 4 43 8 37 0 0 0 0 0 pair_query0301.permutations pair_query0537.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair0537 301 537 69 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0537 holo_map069 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8
    37 43 64 1 30 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1207 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 37 8 43 5 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0305 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 8 37 4 5 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2889 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 8 4 64 1 17 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2918 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_0596 :
    rowColumnCheck integerGrams directData pair0301 596 = true :=
  row_decoded_column integerGrams directData pair0301 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0596 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair0596 4 43 9 38 0 0 0 0 0 pair_query0301.permutations pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair0596 301 596 69 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9
    38 43 72 2 24 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 38 9 43 13 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query0646 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 9 38 4 13 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2890 ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 9 4 72 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_0654 :
    rowColumnCheck integerGrams directData pair0301 654 = true :=
  row_decoded_column integerGrams directData pair0301 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0654 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair0654 4 43 10 39 0 0 0 0 0 pair_query0301.permutations pair_query0654.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair0654 301 654 69 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0654 holo_map069 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10
    39 43 200 2 24 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 39 10 43 141 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 39 4 141 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2891 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 10 4 200 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2920 ordered_query0674
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_0711 :
    rowColumnCheck integerGrams directData pair0301 711 = true :=
  row_decoded_column integerGrams directData pair0301 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0711 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair0711 4 43 11 40 0 0 0 0 0 pair_query0301.permutations pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair0711 301 711 69 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11
    40 43 192 2 24 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 40 11 43 133 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query0780 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 11 40 4 133 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2892 ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 11 4 192 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2921 ordered_query0741
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_0767 :
    rowColumnCheck integerGrams directData pair0301 767 = true :=
  row_decoded_column integerGrams directData pair0301 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0767 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0301 pair0767 4 43 12 41 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0301.permutations
    pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData pair0301 pair0767 301 767 69 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0301 pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 41 43 68 1 20 27 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0827 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 41 12 43 1 1 4 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0309 ordered_query0847 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 12 41 4 1 1 16 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2893 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0654 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 41 12 4 68 1 37 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2922 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1510 (by decide +kernel) )) scalar030_02)

theorem coefficient_0301_1220 :
    rowColumnCheck integerGrams directData pair0301 1220 = true :=
  row_decoded_column integerGrams directData pair0301 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1220 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair1220 4 43 21 44 0 0 0 0 0 pair_query0301.permutations pair_query1220.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair1220 301 1220 69 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1220 holo_map069 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    21 44 43 66 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 44 21 43 7 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query1450 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 21 44 4 7 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2902 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 44 21 4 66 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2925 ordered_query1411 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_1515 :
    rowColumnCheck integerGrams directData pair0301 1515 = true :=
  row_decoded_column integerGrams directData pair0301 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1515 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair1515 4 43 28 45 0 0 0 0 0 pair_query0301.permutations pair_query1515.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair1515 301 1515 69 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1515 holo_map069 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    28 45 43 98 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 45 28 43 39 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query1919 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 28 45 4 39 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2909 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45 28 4 98 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2926 ordered_query1880 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_1761 :
    rowColumnCheck integerGrams directData pair0301 1761 = true :=
  row_decoded_column integerGrams directData pair0301 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1761 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair1761 4 43 35 46 0 0 0 0 0 pair_query0301.permutations pair_query1761.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair1761 301 1761 69 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1761 holo_map069 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    35 46 43 96 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 46 35 43 37 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query2388 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 35 46 4 37 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2916 ordered_query3086
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 46 35 4 96 2 5 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2927 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_2083 :
    rowColumnCheck integerGrams directData pair0301 2083 = true :=
  row_decoded_column integerGrams directData pair0301 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2083 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0301 pair2083 4 43 47 62 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0301.permutations
    pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData pair0301 pair2083 301 2083 69 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0301
    pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 62 43 21 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0315 ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    62 47 43 80 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0330 ordered_query3192 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 47 62 4 80 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2928 ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 43 62 47 4 21 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2943 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0301_2154 :
    rowColumnCheck integerGrams directData pair0301 2154 = true :=
  row_decoded_column integerGrams directData pair0301 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2154 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair2154 4 43 51 63 0 0 0 0 0 pair_query0301.permutations pair_query2154.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair2154 301 2154 69 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2154 holo_map069 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 51 63 43 17 1 4 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0196 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 63 51 43 84 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query3460 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 63 4 84 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2932 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 63 51 4 17 1 26 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2944 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1054 (by decide +kernel) )) scalar065_10)

theorem coefficient_0301_2163 :
    rowColumnCheck integerGrams directData pair0301 2163 = true :=
  row_decoded_column integerGrams directData pair0301 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2163 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301
    pair2163 4 43 52 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0301.permutations pair_query2163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0301 pair2163 301 2163 69 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2163 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 52 57 43 81 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0320 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57 52 43 20 2 1 22 28 1
    (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0325 ordered_query3527 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 52 57 4 20 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2933
    ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 57 52 4 81 2 21 18 28
    (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2938 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0301_2181 :
    rowColumnCheck integerGrams directData pair0301 2181 = true :=
  row_decoded_column integerGrams directData pair0301 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2181 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0301 pair2181 4 43 53 61 0 0 0 0 0 pair_query0301.permutations pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0301 pair2181 301 2181 69 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    4 53 61 43 85 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 53 43 16 1 4 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 61 4 16 1 36 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2934 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 53 4 85 2 23 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2942 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0302_0302 :
    rowColumnCheck integerGrams directData pair0302 302 = true :=
  row_decoded_column integerGrams directData pair0302 pair0302 302 pair_query0302.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair0302 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0302 pair0302 4 44 4 44 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0302.permutations
    pair_query0302.permutations (row_hnum_of_cached_queries integerGrams directData pair0302 pair0302 302 302 7 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0302
    pair_query0302 holo_map007 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 44 44 0 0 4 44 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0312 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 44 4 44 7 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0312 ordered_query0312 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 4 44 4 7 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2952 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    44 4 4 0 0 44 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2992 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2952 (by decide +kernel) )) scalar030_06)

theorem coefficient_0302_0977 :
    rowColumnCheck integerGrams directData pair0302 977 = true :=
  row_decoded_column integerGrams directData pair0302 pair0977 977 pair_query0977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair0977 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0302
    pair0977 4 44 16 41 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0302.permutations pair_query0977.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0302 pair0977 302 977 7 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0302 pair_query0977 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 41 44 6 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query2791 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 16 44 1 1 4 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0309 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 16 41 4 1 1 17 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2964
    ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 41 16 4 6 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2989 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0302_1167 :
    rowColumnCheck integerGrams directData pair0302 1167 = true :=
  row_decoded_column integerGrams directData pair0302 pair1167 1167 pair_query1167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1167 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0302
    pair1167 4 44 20 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0302.permutations pair_query1167.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0302 pair1167 302 1167 7 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1167 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 37 44 2 1 4 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0288 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37
    20 44 5 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0305 ordered_query1384 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 20 37 4 5 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2968 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 20 4 2 1 17 14 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2985 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694 (by decide +kernel) ))
    scalar030_03)

theorem coefficient_0302_1219 :
    rowColumnCheck integerGrams directData pair0302 1219 = true :=
  row_decoded_column integerGrams directData pair0302 pair1219 1219 pair_query1219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0302 pair1219 4 44 21 43 0 0 0 0 0 pair_query0302.permutations pair_query1219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0302 pair1219 302 1219 7 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1219 holo_map007 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 21 43
    44 66 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 43 21 44 69 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 43 4 69 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2969 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 43 21 4 66 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2991 ordered_query1411 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0302_1263 :
    rowColumnCheck integerGrams directData pair0302 1263 = true :=
  row_decoded_column integerGrams directData pair0302 pair1263 1263 pair_query1263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1263 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0302 pair1263 4 44 22 42 0 0 0 0 0 pair_query0302.permutations pair_query1263.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0302 pair1263 302 1263 7 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1263 holo_map007 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 22 42
    44 70 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 42 22 44 65 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query1518 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 22 42 4 65 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2970 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 22 4 70 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2990 ordered_query1478 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0302_1477 :
    rowColumnCheck integerGrams directData pair0302 1477 = true :=
  row_decoded_column integerGrams directData pair0302 pair1477 1477 pair_query1477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1477 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0302 pair1477 4 44 27 46 0 0 0 0 0 pair_query0302.permutations pair_query1477.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0302 pair1477 302 1477 7 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1477 holo_map007 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 46
    44 34 1 4 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 46 27 44 37 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query1853 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 27 46 4 37 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2975 ordered_query3086
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 27 4 34 1 27 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2994 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0302_1728 :
    rowColumnCheck integerGrams directData pair0302 1728 = true :=
  row_decoded_column integerGrams directData pair0302 pair1728 1728 pair_query1728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1728 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0302 pair1728 4 44 34 45 0 0 0 0 0 pair_query0302.permutations pair_query1728.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0302 pair1728 302 1728 7 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1728 holo_map007 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 45
    44 32 1 4 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 45 34 44 39 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query2322 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 34 45 4 39 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2982 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 34 4 32 1 37 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) )) scalar065_10)

theorem coefficient_0302_2155 :
    rowColumnCheck integerGrams directData pair0302 2155 = true :=
  row_decoded_column integerGrams directData pair0302 pair2155 2155 pair_query2155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair2155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0302 pair2155 4 44 51 64 0 0 0 0 0 pair_query0302.permutations pair_query2155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0302 pair2155 302 2155 7 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0302 pair_query2155 holo_map007 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 64
    44 17 1 4 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 51 44 22 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query3461 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 51 64 4 22 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2999 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 64 51 4 17 1 27 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3012 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0302_2194 :
    rowColumnCheck integerGrams directData pair0302 2194 = true :=
  row_decoded_column integerGrams directData pair0302 pair2194 2194 pair_query2194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair2194 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0302 pair2194 4 44 54 61 0 0 0 0 0 pair_query0302.permutations pair_query2194.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0302 pair2194 302 2194 7 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0302 pair_query2194 holo_map007 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 54 61
    44 23 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query4131 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 61 54 44 16 1 4 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 61 4 16 1 37 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3002 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 61 54 4 23 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query3009 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0303_0303 :
    rowColumnCheck integerGrams directData pair0303 303 = true :=
  row_decoded_column integerGrams directData pair0303 pair0303 303 pair_query0303.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair0303 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0303 pair0303 4 45 4 45 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0303.permutations
    pair_query0303.permutations (row_hnum_of_cached_queries integerGrams directData pair0303 pair0303 303 303 39 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0303
    pair_query0303 holo_map039 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 45 45 0 0 4 45 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0313 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 45 4 45 39 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0313 ordered_query0313 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 4 45 4 39 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3019 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    45 4 4 0 0 45 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3060 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3019 (by decide +kernel) )) scalar030_06)

theorem coefficient_0303_1176 :
    rowColumnCheck integerGrams directData pair0303 1176 = true :=
  row_decoded_column integerGrams directData pair0303 pair1176 1176 pair_query1176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1176 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0303 pair1176 4 45 20 46 0 0 0 0 0 pair_query0303.permutations pair_query1176.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0303 pair1176 303 1176 39 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1176 holo_map039 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20
    46 45 2 1 4 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 46 20 45 37 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query1385 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 20 46 4 37 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3035 ordered_query3086
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 20 4 2 1 27 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3061 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0303_1306 :
    rowColumnCheck integerGrams directData pair0303 1306 = true :=
  row_decoded_column integerGrams directData pair0303 pair1306 1306 pair_query1306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1306 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0303
    pair1306 4 45 23 41 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0303.permutations pair_query1306.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0303 pair1306 303 1306 39 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1306 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 41 45 38 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query2792 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 23 45 1 1 4 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0309 ordered_query1586 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 23 41 4 1 1 18 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3038
    ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 41 23 4 38 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3056 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0303_1468 :
    rowColumnCheck integerGrams directData pair0303 1468 = true :=
  row_decoded_column integerGrams directData pair0303 pair1468 1468 pair_query1468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1468 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0303
    pair1468 4 45 27 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0303.permutations pair_query1468.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0303 pair1468 303 1468 39 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1468 holo_map039
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 37 45 34 1 4 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0295 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37
    27 45 5 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0305 ordered_query1854 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 27 37 4 5 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3042 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 27 4 34 1 17 14 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3052 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694 (by decide +kernel) ))
    scalar030_03)

theorem coefficient_0303_1513 :
    rowColumnCheck integerGrams directData pair0303 1513 = true :=
  row_decoded_column integerGrams directData pair0303 pair1513 1513 pair_query1513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1513 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0303 pair1513 4 45 28 43 0 0 0 0 0 pair_query0303.permutations pair_query1513.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0303 pair1513 303 1513 39 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1513 holo_map039 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 28 43
    45 98 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 43 28 45 69 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 43 4 69 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3043 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 28 4 98 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3058 ordered_query1880 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0303_1550 :
    rowColumnCheck integerGrams directData pair0303 1550 = true :=
  row_decoded_column integerGrams directData pair0303 pair1550 1550 pair_query1550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1550 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0303 pair1550 4 45 29 42 0 0 0 0 0 pair_query0303.permutations pair_query1550.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0303 pair1550 303 1550 39 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1550 holo_map039 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 29 42
    45 102 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query2859 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 42 29 45 65 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query1988 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 29 42 4 65 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3044 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 42 29 4 102 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3057 ordered_query1947
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0303_1727 :
    rowColumnCheck integerGrams directData pair0303 1727 = true :=
  row_decoded_column integerGrams directData pair0303 pair1727 1727 pair_query1727.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1727 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0303 pair1727 4 45 34 44 0 0 0 0 0 pair_query0303.permutations pair_query1727.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0303 pair1727 303 1727 39 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1727 holo_map039 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34
    44 45 32 1 4 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 44 34 45 7 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query2323 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 34 44 4 7 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3049 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 34 4 32 1 27 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3059 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1094 (by decide +kernel) )) scalar065_10)

theorem coefficient_0303_2156 :
    rowColumnCheck integerGrams directData pair0303 2156 = true :=
  row_decoded_column integerGrams directData pair0303 pair2156 2156 pair_query2156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair2156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0303 pair2156 4 45 51 65 0 0 0 0 0 pair_query0303.permutations pair_query2156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0303 pair2156 303 2156 39 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0303 pair_query2156 holo_map039 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 65
    45 17 1 4 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query4400 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0198 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 51 45 54 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query3462 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 51 65 4 54 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3066 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 65 51 4 17 1 28 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3080 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1134 (by decide +kernel) )) scalar065_10)

theorem coefficient_0303_2206 :
    rowColumnCheck integerGrams directData pair0303 2206 = true :=
  row_decoded_column integerGrams directData pair0303 pair2206 2206 pair_query2206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair2206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0303 pair2206 4 45 55 61 0 0 0 0 0 pair_query0303.permutations pair_query2206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0303 pair2206 303 2206 39 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0303 pair_query2206 holo_map039 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 55 61
    45 55 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query4132 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 61 55 45 16 1 4 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 55 61 4 16 1 38 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3070 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 61 55 4 55 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query3076 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0304_0304 :
    rowColumnCheck integerGrams directData pair0304 304 = true :=
  row_decoded_column integerGrams directData pair0304 pair0304 304 pair_query0304.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair0304 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0304 pair0304 4 46 4 46 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0304.permutations
    pair_query0304.permutations (row_hnum_of_cached_queries integerGrams directData pair0304 pair0304 304 304 37 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0304
    pair_query0304 holo_map037 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 46 46 0 0 4 46 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0314 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 46 4 46 37 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0314 ordered_query0314 First066Data.first066_mixed_map037
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 4 46 4 37 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3086 ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 46 4 4 0 0 46 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3128 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3086 (by decide +kernel) )) scalar030_06)

theorem coefficient_0304_1175 :
    rowColumnCheck integerGrams directData pair0304 1175 = true :=
  row_decoded_column integerGrams directData pair0304 pair1175 1175 pair_query1175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1175 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0304 pair1175 4 46 20 45 0 0 0 0 0 pair_query0304.permutations pair_query1175.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0304 pair1175 304 1175 37 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1175 holo_map037 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20
    45 46 2 1 4 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 45 20 46 39 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query1386 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 20 45 4 39 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3102 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 20 4 2 1 37 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3127 ordered_query1344
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) )) scalar065_10)

theorem coefficient_0304_1475 :
    rowColumnCheck integerGrams directData pair0304 1475 = true :=
  row_decoded_column integerGrams directData pair0304 pair1475 1475 pair_query1475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1475 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0304 pair1475 4 46 27 44 0 0 0 0 0 pair_query0304.permutations pair_query1475.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0304 pair1475 304 1475 37 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1475 holo_map037 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27
    44 46 34 1 4 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 44 27 46 7 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query1855 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 27 44 4 7 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3109 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 27 4 34 1 37 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3126 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) )) scalar065_10)

theorem coefficient_0304_1586 :
    rowColumnCheck integerGrams directData pair0304 1586 = true :=
  row_decoded_column integerGrams directData pair0304 pair1586 1586 pair_query1586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1586 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0304
    pair1586 4 46 30 41 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0304.permutations pair_query1586.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0304 pair1586 304 1586 37 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1586 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 41 46 36 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0298 ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    30 46 1 1 4 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0309 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 30 41 4 1 1 19 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3112 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0774 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 41 30 4 36 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3123 ordered_query2014 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) )) scalar030_04)

theorem coefficient_0304_1720 :
    rowColumnCheck integerGrams directData pair0304 1720 = true :=
  row_decoded_column integerGrams directData pair0304 pair1720 1720 pair_query1720.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1720 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0304
    pair1720 4 46 34 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0304.permutations pair_query1720.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0304 pair1720 304 1720 37 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1720 holo_map037
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 37 46 32 1 4 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0302 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37
    34 46 5 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0305 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 37 4 5 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3116 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 34 4 32 1 17 14 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3119 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694 (by decide +kernel) ))
    scalar030_03)

theorem coefficient_0304_1758 :
    rowColumnCheck integerGrams directData pair0304 1758 = true :=
  row_decoded_column integerGrams directData pair0304 pair1758 1758 pair_query1758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1758 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0304 pair1758 4 46 35 43 0 0 0 0 0 pair_query0304.permutations pair_query1758.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0304 pair1758 304 1758 37 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1758 holo_map037 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 35 43
    46 96 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 43 35 46 69 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 43 4 69 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3117 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 35 4 96 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3125 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0304_1788 :
    rowColumnCheck integerGrams directData pair0304 1788 = true :=
  row_decoded_column integerGrams directData pair0304 pair1788 1788 pair_query1788.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1788 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0304 pair1788 4 46 36 42 0 0 0 0 0 pair_query0304.permutations pair_query1788.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0304 pair1788 304 1788 37 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1788 holo_map037 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 36 42
    46 100 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 36 46 65 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 36 42 4 65 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3118 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 42 36 4 100 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3124 ordered_query2416
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0304_2157 :
    rowColumnCheck integerGrams directData pair0304 2157 = true :=
  row_decoded_column integerGrams directData pair0304 pair2157 2157 pair_query2157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair2157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0304 pair2157 4 46 51 66 0 0 0 0 0 pair_query0304.permutations pair_query2157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0304 pair2157 304 2157 37 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0304 pair_query2157 holo_map037 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 66
    46 17 1 4 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 51 46 52 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query3463 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 51 66 4 52 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3133 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66 51 4 17 1 29 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3148 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1174 (by decide +kernel) )) scalar065_10)

theorem coefficient_0304_2217 :
    rowColumnCheck integerGrams directData pair0304 2217 = true :=
  row_decoded_column integerGrams directData pair0304 pair2217 2217 pair_query2217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair2217 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0304 pair2217 4 46 56 61 0 0 0 0 0 pair_query0304.permutations pair_query2217.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0304 pair2217 304 2217 37 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0304 pair_query2217 holo_map037 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 56 61
    46 53 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query4133 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 56 46 16 1 4 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 61 4 16 1 39 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1574 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 61 56 4 53 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3143 ordered_query3756 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0305_0051 :
    rowColumnCheck integerGrams directData pair0305 51 = true :=
  row_decoded_column integerGrams directData pair0305 pair0051 51 pair_query0051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0051 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0305 pair0051 4 47 0 51 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0305.permutations
    pair_query0051.permutations (row_hnum_of_cached_queries integerGrams directData pair0305 pair0051 305 51 21 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0305
    pair_query0051 holo_map021 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 51 47 4 1 10 18 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    51 0 47 17 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0319 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 51 4 17 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 51 0 4 4 1 8 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3200 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0320 (by decide +kernel) )) scalar030_05)

theorem coefficient_0305_0305 :
    rowColumnCheck integerGrams directData pair0305 305 = true :=
  row_decoded_column integerGrams directData pair0305 pair0305 305 pair_query0305.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0305 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0305
    pair0305 4 47 4 47 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0305.permutations pair_query0305.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0305 pair0305 305 305 21 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0305 holo_map021 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 47 47 0 0 4 47 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0272
    ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 4 47 21 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0315 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 47 4 21 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3153 ordered_query3153 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 4 4 0 0 47 4 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3196 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3153 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0305_0368 :
    rowColumnCheck integerGrams directData pair0305 368 = true :=
  row_decoded_column integerGrams directData pair0305 pair0368 368 pair_query0368.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0368 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0305 pair0368 4 47 5 48 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0305.permutations
    pair_query0368.permutations (row_hnum_of_cached_queries integerGrams directData pair0305 pair0368 305 368 21 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0305
    pair_query0368 holo_map021 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 48 47 8 1 1 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0273 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    48 5 47 29 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0316 ordered_query0382 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 5 48 4 29 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3154
    ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 5 4 8 1 8 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0331
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0305_0430 :
    rowColumnCheck integerGrams directData pair0305 430 = true :=
  row_decoded_column integerGrams directData pair0305 pair0430 430 pair_query0430.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0430 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0305 pair0430 4 47 6 49 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0305.permutations
    pair_query0430.permutations (row_hnum_of_cached_queries integerGrams directData pair0305 pair0430 305 430 21 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0305
    pair_query0430 holo_map021 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 49 47 136 1 1 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0274 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    49 6 47 157 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0317 ordered_query0449 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 6 49 4 157 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3155
    ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 6 4 136 1 8 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0331
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0305_0491 :
    rowColumnCheck integerGrams directData pair0305 491 = true :=
  row_decoded_column integerGrams directData pair0305 pair0491 491 pair_query0491.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0491 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0305 pair0491 4 47 7 50 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0305.permutations
    pair_query0491.permutations (row_hnum_of_cached_queries integerGrams directData pair0305 pair0491 305 491 21 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0305
    pair_query0491 holo_map021 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 50 47 128 1 1 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0275 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    50 7 47 149 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0318 ordered_query0516 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7 50 4 149 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3156
    ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 7 4 128 1 8 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3199 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0331
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0305_0553 :
    rowColumnCheck integerGrams directData pair0305 553 = true :=
  row_decoded_column integerGrams directData pair0305 pair0553 553 pair_query0553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0553 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0305 pair0553 4 47 8 53 0 0 0 0 0 pair_query0305.permutations pair_query0553.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0305 pair0553 305 553 21 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0553 holo_map021 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 53
    47 64 1 30 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1218 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 8 47 85 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 53 4 85 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3157 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 8 4 64 1 8 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0340 (by decide +kernel) )) scalar065_10)

theorem coefficient_0305_0778 :
    rowColumnCheck integerGrams directData pair0305 778 = true :=
  row_decoded_column integerGrams directData pair0305 pair0778 778 pair_query0778.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0778 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0305 pair0778 4 47 12 52 0 0 0 0 0 pair_query0305.permutations pair_query0778.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0305 pair0778 305 778 21 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0778 holo_map021 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 52
    47 68 1 20 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0818 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 12 47 81 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 52 4 81 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3161 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 12 4 68 1 8 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0350 (by decide +kernel) )) scalar065_10)

theorem coefficient_0305_1184 :
    rowColumnCheck integerGrams directData pair0305 1184 = true :=
  row_decoded_column integerGrams directData pair0305 pair1184 1184 pair_query1184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1184 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0305 pair1184 4 47 20 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0305.permutations
    pair_query1184.permutations (row_hnum_of_cached_queries integerGrams directData pair0305 pair1184 305 1184 21 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0305
    pair_query1184 holo_map021 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 54 47 2 1 4 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0288 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0178 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 54 20 47 23 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0322 ordered_query1387 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 20 54 4 23 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3169 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    54 20 4 2 1 8 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3203 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0334 (by decide +kernel) )) scalar063_03)

theorem coefficient_0305_1486 :
    rowColumnCheck integerGrams directData pair0305 1486 = true :=
  row_decoded_column integerGrams directData pair0305 pair1486 1486 pair_query1486.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1486 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0305 pair1486 4 47 27 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0305.permutations
    pair_query1486.permutations (row_hnum_of_cached_queries integerGrams directData pair0305 pair1486 305 1486 21 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0305
    pair_query1486 holo_map021 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 55 47 34 1 4 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0295 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0178 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 55 27 47 55 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0323 ordered_query1856 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 27 55 4 55 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3176 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    55 27 4 34 1 8 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3204 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0334 (by decide +kernel) )) scalar063_03)

theorem coefficient_0305_1739 :
    rowColumnCheck integerGrams directData pair0305 1739 = true :=
  row_decoded_column integerGrams directData pair0305 pair1739 1739 pair_query1739.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1739 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0305 pair1739 4 47 34 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0305.permutations
    pair_query1739.permutations (row_hnum_of_cached_queries integerGrams directData pair0305 pair1739 305 1739 21 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0305
    pair_query1739 holo_map021 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 56 47 32 1 4 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0302 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0178 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 56 34 47 53 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0324 ordered_query2325 First066Data.first066_mixed_map053
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 34 56 4 53 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3183 ordered_query3756 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 56 34 4 32 1 8 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3205 ordered_query2282 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0334 (by decide +kernel) )) scalar063_03)

theorem coefficient_0305_1837 :
    rowColumnCheck integerGrams directData pair0305 1837 = true :=
  row_decoded_column integerGrams directData pair0305 pair1837 1837 pair_query1837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1837 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0305 pair1837 4 47 37 61 0 0 0 0 0 pair_query0305.permutations pair_query1837.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0305 pair1837 305 1837 21 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1837 holo_map021 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    37 61 47 5 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0305 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 37 47 16 1 4 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 61 4 16 1 20 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 61 37 4 5 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3210 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0305_1943 :
    rowColumnCheck integerGrams directData pair0305 1943 = true :=
  row_decoded_column integerGrams directData pair0305 pair1943 1943 pair_query1943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1943 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0305 pair1943 4 47 41 57 0 0 0 0 0 pair_query0305.permutations pair_query1943.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0305 pair1943 305 1943 21 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1943 holo_map021 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 57 47 1 1 4 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 57 41 47 20 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0325 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 57 4 20 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query3823
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 41 4 1 1 20 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) )) scalar065_10)

theorem coefficient_0305_1974 :
    rowColumnCheck integerGrams directData pair0305 1974 = true :=
  row_decoded_column integerGrams directData pair0305 pair1974 1974 pair_query1974.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1974 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0305
    pair1974 4 47 42 63 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0305.permutations pair_query1974.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0305 pair1974 305 1974 21 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1974 holo_map021
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 42 63 47 65 2 9 25 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0310 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 63 42 47 84 2 8 25 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0331 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 63 4 84 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3191
    ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 63 42 4 65 2 20 18 28
    1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3212 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0305_1997 :
    rowColumnCheck integerGrams directData pair0305 1997 = true :=
  row_decoded_column integerGrams directData pair0305 pair1997 1997 pair_query1997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1997 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0305 pair1997 4 47 43 62 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0305.permutations
    pair_query1997.permutations (row_hnum_of_cached_queries integerGrams directData pair0305 pair1997 305 1997 21 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0305
    pair_query1997 holo_map021 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 43 62 47 69 2 8 25 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0311 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    62 43 47 80 2 9 25 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0330 ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 62 4 80 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3192 ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 62 43 4 69 2 20 19 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3211 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0306_0117 :
    rowColumnCheck integerGrams directData pair0306 117 = true :=
  row_decoded_column integerGrams directData pair0306 pair0117 117 pair_query0117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0117 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0306
    pair0117 4 48 1 51 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0306.permutations pair_query0117.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0306 pair0117 306 117 29 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0117 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 51 48 12 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 1 48 17 1 4 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0319 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 51 4 17 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3217
    ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 1 4 12 2 6 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0306_0306 :
    rowColumnCheck integerGrams directData pair0306 306 = true :=
  row_decoded_column integerGrams directData pair0306 pair0306 306 pair_query0306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0306 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0306 pair0306 4 48 4 48 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0306.permutations
    pair_query0306.permutations (row_hnum_of_cached_queries integerGrams directData pair0306 pair0306 306 306 29 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0306
    pair_query0306 holo_map029 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 48 48 0 0 4 48 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0316 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 48 4 48 29 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0316 ordered_query0316 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 4 48 4 29 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3220 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    48 4 4 0 0 48 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3264 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3220 (by decide +kernel) )) scalar030_06)

theorem coefficient_0306_0367 :
    rowColumnCheck integerGrams directData pair0306 367 = true :=
  row_decoded_column integerGrams directData pair0306 pair0367 367 pair_query0367.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0367 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0306
    pair0367 4 48 5 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0306.permutations pair_query0367.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0306 pair0367 306 367 29 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0367 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 47 48 8 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0273
    ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 5 48 21 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0315 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 48 5 47 4 21 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3221 ordered_query3153 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 5 4 8 1 18 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3263 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0306_0431 :
    rowColumnCheck integerGrams directData pair0306 431 = true :=
  row_decoded_column integerGrams directData pair0306 pair0431 431 pair_query0431.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0431 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0306 pair0431 4 48 6 50 0 0 0 0 0 pair_query0306.permutations pair_query0431.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0306 pair0431 306 431 29 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0431 holo_map029 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 50
    48 136 1 1 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 50 6 48 149 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query0450 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 6 50 4 149 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3222 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 6 4 136 1 28 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0306_0490 :
    rowColumnCheck integerGrams directData pair0306 490 = true :=
  row_decoded_column integerGrams directData pair0306 pair0490 490 pair_query0490.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0490 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0306 pair0490 4 48 7 49 0 0 0 0 0 pair_query0306.permutations pair_query0490.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0306 pair0490 306 490 29 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0490 holo_map029 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 49
    48 128 1 1 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 49 7 48 157 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query0517 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 7 49 4 157 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3223 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 7 4 128 1 38 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3265 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0306_0611 :
    rowColumnCheck integerGrams directData pair0306 611 = true :=
  row_decoded_column integerGrams directData pair0306 pair0611 611 pair_query0611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0611 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0306 pair0611 4 48 9 53 0 0 0 0 0 pair_query0306.permutations pair_query0611.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0306 pair0611 306 611 29 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0611 holo_map029 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9 53
    48 72 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 9 48 85 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 53 4 85 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3225 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 9 4 72 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0306_0832 :
    rowColumnCheck integerGrams directData pair0306 832 = true :=
  row_decoded_column integerGrams directData pair0306 pair0832 832 pair_query0832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0832 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0306 pair0832 4 48 13 52 0 0 0 0 0 pair_query0306.permutations pair_query0832.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0306 pair0832 306 832 29 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0832 holo_map029 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13 52
    48 76 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 13 48 81 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 13 52 4 81 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3229 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 13 4 76 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
