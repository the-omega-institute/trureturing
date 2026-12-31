/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch003.coefficient_0272_1875
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0272_1875 :
    rowColumnCheck integerGrams directData pair0272 1875 = true :=
  row_decoded_column integerGrams directData pair0272 pair1875 1875 pair_query1875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair1875 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair1875 4 14 39 42 0 0 0 0 0 pair_query0272.permutations pair_query1875.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair1875 272 1875 204 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query1875 holo_map204 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    39 42 14 141 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 39 14 65 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 42 4 65 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0977 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 39 4 141 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0980 ordered_query2617 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_2110 :
    rowColumnCheck integerGrams directData pair0272 2110 = true :=
  row_decoded_column integerGrams directData pair0272 pair2110 2110 pair_query2110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair2110 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair2110 4 14 49 52 0 0 0 0 0 pair_query0272.permutations pair_query2110.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair2110 272 2110 204 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query2110 holo_map204 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    49 52 14 157 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 49 14 81 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 52 4 81 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0987 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 49 4 157 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0990 ordered_query3287 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0272_2245 :
    rowColumnCheck integerGrams directData pair0272 2245 = true :=
  row_decoded_column integerGrams directData pair0272 pair2245 2245 pair_query2245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0272 pair2245 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0272 pair2245 4 14 59 62 0 0 0 0 0 pair_query0272.permutations pair_query2245.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0272 pair2245 272 2245 204 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0272 pair_query2245 holo_map204 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    59 62 14 156 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query4168 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 59 14 80 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 62 4 80 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0997 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 62 59 4 156 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1000 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_0011 :
    rowColumnCheck integerGrams directData pair0273 11 = true :=
  row_decoded_column integerGrams directData pair0273 pair0011 11 pair_query0011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair0011 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair0011 4 15 0 11 0 0 0 0 0 pair_query0273.permutations pair_query0011.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair0011 273 11 196 2 10 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query0011 holo_map196 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    11 15 4 1 10 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0423 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 11 0 15 192 2 24 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0672
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 11 4 192 2 17 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1005 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 0 4 4 1 33 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query0004 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1320 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_0076 :
    rowColumnCheck integerGrams directData pair0273 76 = true :=
  row_decoded_column integerGrams directData pair0273 pair0076 76 pair_query0076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair0076 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0273 pair0076 4 15 1 10 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0273.permutations
    pair_query0076.permutations (row_hnum_of_cached_queries integerGrams directData pair0273 pair0076 273 76 196 2 10 9 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0273
    pair_query0076 holo_map196 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 10 15 12 2 10 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0269 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    10 1 15 200 2 24 8 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0278 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0680 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 10 4 200 2 19 21 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1006 ordered_query0674 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    10 1 4 12 2 27 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1015 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0757 (by decide +kernel) )) scalar047_00)

theorem coefficient_0273_0140 :
    rowColumnCheck integerGrams directData pair0273 140 = true :=
  row_decoded_column integerGrams directData pair0273 pair0140 140 pair_query0140.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair0140 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273
    pair0140 4 15 2 9 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0273.permutations pair_query0140.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0273 pair0140 273 140 196 2 10 8 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0273 pair_query0140
    holo_map196 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 9 15 140 2 10 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0270 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    9 2 15 72 2 24 8 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0680 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 9 4 72 2 19 21 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1007
    ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 2 4 140 2 27 1 28 (-1) 1
    (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0757
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0273_0203 :
    rowColumnCheck integerGrams directData pair0273 203 = true :=
  row_decoded_column integerGrams directData pair0273 pair0203 203 pair_query0203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair0203 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair0203 4 15 3 8 0 0 0 0 0 pair_query0273.permutations pair_query0203.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair0203 273 203 196 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query0203 holo_map196 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    3 8 15 132 2 10 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0271 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0300 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 8 3 15 64 1 30 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 8 4 64 1 13 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0540 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 3 4 132 2 25 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0205 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_0273 :
    rowColumnCheck integerGrams directData pair0273 273 = true :=
  row_decoded_column integerGrams directData pair0273 pair0273 273 pair_query0273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair0273 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0273 pair0273 4 15 4 15 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0273.permutations
    pair_query0273.permutations (row_hnum_of_cached_queries integerGrams directData pair0273 pair0273 273 273 196 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0273
    pair_query0273 holo_map196 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 15 15 0 0 4 15 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0283 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 15 4 15 196 2 20 20 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0283 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 15 4 196 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1009 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    15 4 4 0 0 15 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1020 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1009 (by decide +kernel) )) scalar047_03)

theorem coefficient_0273_0334 :
    rowColumnCheck integerGrams directData pair0273 334 = true :=
  row_decoded_column integerGrams directData pair0273 pair0334 334 pair_query0334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair0334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair0334 4 15 5 14 0 0 0 0 0 pair_query0273.permutations pair_query0334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair0334 273 334 196 2 10 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query0334 holo_map196 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    5 14 15 8 1 1 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0063 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 14 5 15 204 2 20 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 14 4 204 2 27 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 5 4 8 1 33 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1331 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_0394 :
    rowColumnCheck integerGrams directData pair0273 394 = true :=
  row_decoded_column integerGrams directData pair0273 pair0394 394 pair_query0394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair0394 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair0394 4 15 6 13 0 0 0 0 0 pair_query0273.permutations pair_query0394.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair0394 273 394 196 2 10 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query0394 holo_map196 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    6 13 15 136 1 1 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0063 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 13 6 15 76 2 20 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 13 4 76 2 27 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 6 4 136 1 33 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query1018 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1331 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_0453 :
    rowColumnCheck integerGrams directData pair0273 453 = true :=
  row_decoded_column integerGrams directData pair0273 pair0453 453 pair_query0453.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair0453 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0273 pair0453 4 15 7 12 (-184442809528552495319483134050) 57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335 pair_query0273.permutations
    pair_query0453.permutations (row_hnum_of_cached_queries integerGrams directData pair0273 pair0453 273 453 196 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0273 pair_query0453 holo_map196 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 12 15 128 1 1 3 40 1 1 57733260208285083762609634365
    57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0043 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 12 7 15 68 1 20 23 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0823 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 12 4 68 1 33 30 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1012 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1350 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 12 7 4 128 1 13 11 40 1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0531 (by decide +kernel) )) scalar047_02)

theorem coefficient_0273_1104 :
    rowColumnCheck integerGrams directData pair0273 1104 = true :=
  row_decoded_column integerGrams directData pair0273 pair1104 1104 pair_query1104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair1104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair1104 4 15 19 21 0 0 0 0 0 pair_query0273.permutations pair_query1104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair1104 273 1104 196 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query1104 holo_map196 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    19 21 15 134 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 19 15 66 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 21 4 66 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1024 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 19 4 134 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1026 ordered_query1277 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_1419 :
    rowColumnCheck integerGrams directData pair0273 1419 = true :=
  row_decoded_column integerGrams directData pair0273 pair1419 1419 pair_query1419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair1419 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair1419 4 15 26 28 0 0 0 0 0 pair_query0273.permutations pair_query1419.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair1419 273 1419 196 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query1419 holo_map196 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    26 28 15 166 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 28 26 15 98 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 28 4 98 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1031 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 26 4 166 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1033 ordered_query1746 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_1685 :
    rowColumnCheck integerGrams directData pair0273 1685 = true :=
  row_decoded_column integerGrams directData pair0273 pair1685 1685 pair_query1685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair1685 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair1685 4 15 33 35 0 0 0 0 0 pair_query0273.permutations pair_query1685.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair1685 273 1685 196 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query1685 holo_map196 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    33 35 15 164 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 35 33 15 96 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 35 4 96 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1038 ordered_query2349
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 33 4 164 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1040 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_1902 :
    rowColumnCheck integerGrams directData pair0273 1902 = true :=
  row_decoded_column integerGrams directData pair0273 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair1902 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair1902 4 15 40 42 0 0 0 0 0 pair_query0273.permutations pair_query1902.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair1902 273 1902 196 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query1902 holo_map196 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    40 42 15 133 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 42 40 15 65 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 42 4 65 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1045 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 40 4 133 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1047 ordered_query2684 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_2127 :
    rowColumnCheck integerGrams directData pair0273 2127 = true :=
  row_decoded_column integerGrams directData pair0273 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair2127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair2127 4 15 50 52 0 0 0 0 0 pair_query0273.permutations pair_query2127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair2127 273 2127 196 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query2127 holo_map196 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    50 52 15 149 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 50 15 81 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 52 4 81 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1055 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 50 4 149 3 6 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1057 ordered_query3354 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0273_2252 :
    rowColumnCheck integerGrams directData pair0273 2252 = true :=
  row_decoded_column integerGrams directData pair0273 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0273 pair2252 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0273 pair2252 4 15 60 62 0 0 0 0 0 pair_query0273.permutations pair_query2252.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0273 pair2252 273 2252 196 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0273 pair_query2252 holo_map196 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    60 62 15 148 3 1 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0030 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 60 15 80 2 9 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 62 4 80 2 4 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1065 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 62 60 4 148 3 6 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1067 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0116 (by decide +kernel) )) scalar065_10)

theorem coefficient_0274_0020 :
    rowColumnCheck integerGrams directData pair0274 20 = true :=
  row_decoded_column integerGrams directData pair0274 pair0020 20 pair_query0020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0020 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0274 pair0020 4 16 0 20 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0274.permutations
    pair_query0020.permutations (row_hnum_of_cached_queries integerGrams directData pair0274 pair0020 274 20 6 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0274
    pair_query0020 holo_map006 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 20 16 4 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 0 16 2 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0288 ordered_query0016 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 0 20 4 2 1 10 14 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1072 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0414 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 16 20 0 4 4 1 4 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1092 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0160 (by decide +kernel) )) scalar030_05)

theorem coefficient_0274_0274 :
    rowColumnCheck integerGrams directData pair0274 274 = true :=
  row_decoded_column integerGrams directData pair0274 pair0274 274 pair_query0274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0274 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0274
    pair0274 4 16 4 16 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0274.permutations pair_query0274.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0274 pair0274 274 274 6 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0274 pair_query0274 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 16 16 0 0 4 16 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0272
    ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 4 16 6 2 1 1 28 1 1
    66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0284 ordered_query0284 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 4 16 4 6 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1076 ordered_query1076 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 16 4 4 0 0 16 4 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1088 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1076 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0274_0337 :
    rowColumnCheck integerGrams directData pair0274 337 = true :=
  row_decoded_column integerGrams directData pair0274 pair0337 337 pair_query0337.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0337 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0274 pair0337 4 16 5 17 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0274.permutations
    pair_query0337.permutations (row_hnum_of_cached_queries integerGrams directData pair0274 pair0337 274 337 6 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0274
    pair_query0337 holo_map006 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 17 16 8 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0273 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    17 5 16 14 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0285 ordered_query0351 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 5 17 4 14 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1077
    ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 5 4 8 1 4 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0171
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0274_0399 :
    rowColumnCheck integerGrams directData pair0274 399 = true :=
  row_decoded_column integerGrams directData pair0274 pair0399 399 pair_query0399.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0399 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0274 pair0399 4 16 6 18 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0274.permutations
    pair_query0399.permutations (row_hnum_of_cached_queries integerGrams directData pair0274 pair0399 274 399 6 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0274
    pair_query0399 holo_map006 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 18 16 136 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0274 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    18 6 16 142 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0286 ordered_query0418 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 6 18 4 142 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1078
    ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 6 4 136 1 4 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0171
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0274_0460 :
    rowColumnCheck integerGrams directData pair0274 460 = true :=
  row_decoded_column integerGrams directData pair0274 pair0460 460 pair_query0460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0460 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0274 pair0460 4 16 7 19 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0274.permutations
    pair_query0460.permutations (row_hnum_of_cached_queries integerGrams directData pair0274 pair0460 274 460 6 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0274
    pair_query0460 holo_map006 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 19 16 128 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0275 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    19 7 16 134 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0287 ordered_query0485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 7 19 4 134 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1079
    ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 7 4 128 1 4 11 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0171
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0274_0522 :
    rowColumnCheck integerGrams directData pair0274 522 = true :=
  row_decoded_column integerGrams directData pair0274 pair0522 522 pair_query0522.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0522 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0274 pair0522 4 16 8 22 0 0 0 0 0 pair_query0274.permutations pair_query0522.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0274 pair0522 274 522 6 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0274 pair_query0522 holo_map006 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 22
    16 64 1 30 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 8 16 70 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query0552 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 8 22 4 70 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1080 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 8 4 64 1 4 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) )) scalar065_10)

theorem coefficient_0274_0747 :
    rowColumnCheck integerGrams directData pair0274 747 = true :=
  row_decoded_column integerGrams directData pair0274 pair0747 747 pair_query0747.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair0747 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0274 pair0747 4 16 12 21 0 0 0 0 0 pair_query0274.permutations pair_query0747.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0274 pair0747 274 747 6 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0274 pair_query0747 holo_map006 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 21
    16 68 1 20 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 12 16 66 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query0820 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 12 21 4 66 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1084 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 12 4 68 1 4 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )) scalar065_10)

theorem coefficient_0274_1299 :
    rowColumnCheck integerGrams directData pair0274 1299 = true :=
  row_decoded_column integerGrams directData pair0274 pair1299 1299 pair_query1299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0274 pair1299 4 16 23 34 0 0 0 0 0 pair_query0274.permutations pair_query1299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0274 pair1299 274 1299 6 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0274 pair_query1299 holo_map006 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23
    34 16 38 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0291 ordered_query2294 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 23 16 32 1 4 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1557 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 23 34 4 32 1 30 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1095 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 34 23 4 38 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1106 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0274_1461 :
    rowColumnCheck integerGrams directData pair0274 1461 = true :=
  row_decoded_column integerGrams directData pair0274 pair1461 1461 pair_query1461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1461 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0274 pair1461 4 16 27 30 0 0 0 0 0 pair_query0274.permutations pair_query1461.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0274 pair1461 274 1461 6 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0274 pair_query1461 holo_map006 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27
    30 16 34 1 4 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query2026 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0190 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 30 27 16 36 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0298 ordered_query1825 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 27 30 4 36 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1099 ordered_query2014
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 30 27 4 34 1 20 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1102 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0814 (by decide +kernel) )) scalar065_10)

theorem coefficient_0274_1506 :
    rowColumnCheck integerGrams directData pair0274 1506 = true :=
  row_decoded_column integerGrams directData pair0274 pair1506 1506 pair_query1506.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1506 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0274 pair1506 4 16 28 36 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0274.permutations
    pair_query1506.permutations (row_hnum_of_cached_queries integerGrams directData pair0274 pair1506 274 1506 6 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0274
    pair_query1506 holo_map006 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 28 36 16 98 2 9 25 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0296 ordered_query2428 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 36 28 16 100 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0304 ordered_query1892
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 28 36 4 100 2 24 19 28 (-1) (-1)
    (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1100 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 36 28 4 98 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1108
    ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0274_1543 :
    rowColumnCheck integerGrams directData pair0274 1543 = true :=
  row_decoded_column integerGrams directData pair0274 pair1543 1543 pair_query1543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1543 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0274
    pair1543 4 16 29 35 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0274.permutations pair_query1543.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0274 pair1543 274 1543 6 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0274 pair_query1543 holo_map006
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 29 35 16 102 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0297 ordered_query2361 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 35 29 16 96 2 9 21 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0303 ordered_query1959 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 29 35 4 96 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1101
    ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 35 29 4 102 2 20 19
    28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1107 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0274_1930 :
    rowColumnCheck integerGrams directData pair0274 1930 = true :=
  row_decoded_column integerGrams directData pair0274 pair1930 1930 pair_query1930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair1930 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0274 pair1930 4 16 41 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0274.permutations
    pair_query1930.permutations (row_hnum_of_cached_queries integerGrams directData pair0274 pair1930 274 1930 6 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0274
    pair_query1930 holo_map006 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41 44 16 1 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0309 ordered_query2964 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 44 41 16 7 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0312 ordered_query2763 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 41 44 4 7 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1113 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    44 41 4 1 1 7 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1116 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0294 (by decide +kernel) )) scalar063_03)

theorem coefficient_0274_2145 :
    rowColumnCheck integerGrams directData pair0274 2145 = true :=
  row_decoded_column integerGrams directData pair0274 pair2145 2145 pair_query2145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair2145 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0274 pair2145 4 16 51 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0274.permutations
    pair_query2145.permutations (row_hnum_of_cached_queries integerGrams directData pair0274 pair2145 274 2145 6 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0274
    pair_query2145 holo_map006 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 54 16 17 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0319 ordered_query3634 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 54 51 16 23 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0322 ordered_query3433 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 51 54 4 23 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query1123 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    54 51 4 17 1 7 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1126 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0294 (by decide +kernel) )) scalar063_03)

theorem coefficient_0274_2260 :
    rowColumnCheck integerGrams directData pair0274 2260 = true :=
  row_decoded_column integerGrams directData pair0274 pair2260 2260 pair_query2260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0274 pair2260 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0274 pair2260 4 16 61 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0274.permutations
    pair_query2260.permutations (row_hnum_of_cached_queries integerGrams directData pair0274 pair2260 274 2260 6 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0274
    pair_query2260 holo_map006 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 64 16 16 1 4 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0329 ordered_query4304 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0177 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 64 61 16 22 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0332 ordered_query4103 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 61 64 4 22 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1133 ordered_query4292 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 16 64 61 4 16 1 7 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1136 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0294 (by decide +kernel) )) scalar063_03)

theorem coefficient_0275_0086 :
    rowColumnCheck integerGrams directData pair0275 86 = true :=
  row_decoded_column integerGrams directData pair0275 pair0086 86 pair_query0086.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0086 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0275
    pair0086 4 17 1 20 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0275.permutations pair_query0086.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0275 pair0086 275 86 14 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0086 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 20 17 12 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 1 17 2 1 4 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0288 ordered_query0084 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 1 20 4 2 1 11 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1140
    ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 20 1 4 12 2 2 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1159 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0275_0275 :
    rowColumnCheck integerGrams directData pair0275 275 = true :=
  row_decoded_column integerGrams directData pair0275 pair0275 275 pair_query0275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0275 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0275 pair0275 4 17 4 17 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0275.permutations
    pair_query0275.permutations (row_hnum_of_cached_queries integerGrams directData pair0275 pair0275 275 275 14 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0275
    pair_query0275 holo_map014 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 17 17 0 0 4 17 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0285 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 17 4 17 14 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0285 ordered_query0285 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 4 17 4 14 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1143 ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    17 4 4 0 0 17 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1156 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1143 (by decide +kernel) )) scalar030_06)

theorem coefficient_0275_0336 :
    rowColumnCheck integerGrams directData pair0275 336 = true :=
  row_decoded_column integerGrams directData pair0275 pair0336 336 pair_query0336.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0336 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0275
    pair0336 4 17 5 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0275.permutations pair_query0336.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0275 pair0336 275 336 14 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0336 holo_map014
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 16 17 8 1 1 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0273
    ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 5 17 6 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0284 ordered_query0352 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 17 5 16 4 6 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1144 ordered_query1076 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 5 4 8 1 14 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1155 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0571 (by decide +kernel) )) scalar030_03)

theorem coefficient_0275_0400 :
    rowColumnCheck integerGrams directData pair0275 400 = true :=
  row_decoded_column integerGrams directData pair0275 pair0400 400 pair_query0400.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0400 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0275 pair0400 4 17 6 19 0 0 0 0 0 pair_query0275.permutations pair_query0400.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0275 pair0400 275 400 14 3 1 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0400 holo_map014 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 19
    17 136 1 1 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 19 6 17 134 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query0419 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 19 4 134 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1145 ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 6 4 136 1 24 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1158 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0971 (by decide +kernel) )) scalar065_10)

theorem coefficient_0275_0459 :
    rowColumnCheck integerGrams directData pair0275 459 = true :=
  row_decoded_column integerGrams directData pair0275 pair0459 459 pair_query0459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0459 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0275 pair0459 4 17 7 18 0 0 0 0 0 pair_query0275.permutations pair_query0459.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0275 pair0459 275 459 14 3 1 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0459 holo_map014 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 18
    17 128 1 1 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0064 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 18 7 17 142 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query0486 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 7 18 4 142 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1146 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 7 4 128 1 34 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1371 (by decide +kernel) )) scalar065_10)

theorem coefficient_0275_0580 :
    rowColumnCheck integerGrams directData pair0275 580 = true :=
  row_decoded_column integerGrams directData pair0275 pair0580 580 pair_query0580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0580 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0275 pair0580 4 17 9 22 0 0 0 0 0 pair_query0275.permutations pair_query0580.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0275 pair0580 275 580 14 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0580 holo_map014 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9 22
    17 72 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 9 17 70 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query0620 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 9 22 4 70 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1148 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 9 4 72 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1161 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

theorem coefficient_0275_0801 :
    rowColumnCheck integerGrams directData pair0275 801 = true :=
  row_decoded_column integerGrams directData pair0275 pair0801 801 pair_query0801.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair0801 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0275 pair0801 4 17 13 21 0 0 0 0 0 pair_query0275.permutations pair_query0801.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0275 pair0801 275 801 14 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0275 pair_query0801 holo_map014 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13 21
    17 76 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 13 17 66 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query0888 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 13 21 4 66 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1152 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 13 4 76 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0275_1342 :
    rowColumnCheck integerGrams directData pair0275 1342 = true :=
  row_decoded_column integerGrams directData pair0275 pair1342 1342 pair_query1342.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair1342 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0275 pair1342 4 17 24 34 0 0 0 0 0 pair_query0275.permutations pair_query1342.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0275 pair1342 275 1342 14 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0275 pair_query1342 holo_map014 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 24 34
    17 46 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query2295 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 34 24 17 32 1 4 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1625 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 24 34 4 32 1 31 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1163 ordered_query2282 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 34 24 4 46 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query1173 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0275_1462 :
    rowColumnCheck integerGrams directData pair0275 1462 = true :=
  row_decoded_column integerGrams directData pair0275 pair1462 1462 pair_query1462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0275 pair1462 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0275 pair1462 4 17 27 31 0 0 0 0 0 pair_query0275.permutations pair_query1462.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0275 pair1462 275 1462 14 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0275 pair_query1462 holo_map014 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 31
    17 34 1 4 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query2094 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 31 27 17 44 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query1826 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 27 31 4 44 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1166 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 31 27 4 34 1 21 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1170 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) )) scalar065_10)

theorem coefficient_0276_0151 :
    rowColumnCheck integerGrams directData pair0276 151 = true :=
  row_decoded_column integerGrams directData pair0276 pair0151 151 pair_query0151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair0151 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0276
    pair0151 4 18 2 20 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0276.permutations pair_query0151.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0276 pair0151 276 151 142 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0276 pair_query0151 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 20 18 140 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 2 18 2 1 4 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0288 ordered_query0152 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 2 20 4 2 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1208
    ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 2 4 140 2 2 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1226 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0276_0276 :
    rowColumnCheck integerGrams directData pair0276 276 = true :=
  row_decoded_column integerGrams directData pair0276 pair0276 276 pair_query0276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair0276 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0276 pair0276 4 18 4 18 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0276.permutations
    pair_query0276.permutations (row_hnum_of_cached_queries integerGrams directData pair0276 pair0276 276 276 142 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0276
    pair_query0276 holo_map142 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 18 18 0 0 4 18 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0286 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 18 4 18 142 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0286 ordered_query0286 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 4 18 4 142 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1210 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18
    18 4 4 0 0 18 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1224 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1210 (by decide +kernel) )) scalar030_06)

theorem coefficient_0276_0339 :
    rowColumnCheck integerGrams directData pair0276 339 = true :=
  row_decoded_column integerGrams directData pair0276 pair0339 339 pair_query0339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair0339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0276 pair0339 4 18 5 19 0 0 0 0 0 pair_query0276.permutations pair_query0339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0276 pair0339 276 339 142 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0276 pair_query0339 holo_map142 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    19 18 8 1 1 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0074 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 19 5 18 134 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0287 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 19 4 134 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1211 ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 5 4 8 1 24 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1225 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0971 (by decide +kernel) )) scalar065_10)

theorem coefficient_0276_0397 :
    rowColumnCheck integerGrams directData pair0276 397 = true :=
  row_decoded_column integerGrams directData pair0276 pair0397 397 pair_query0397.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair0397 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0276
    pair0397 4 18 6 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0276.permutations pair_query0397.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0276 pair0397 276 397 142 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0276 pair_query0397 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 16 18 136 1 1 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0274 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 6 18 6 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0284 ordered_query0420 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 6 16 4 6 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1212 ordered_query1076 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 6 4 136 1 14 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1222 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0571 (by decide +kernel) )) scalar030_03)

theorem coefficient_0276_0458 :
    rowColumnCheck integerGrams directData pair0276 458 = true :=
  row_decoded_column integerGrams directData pair0276 pair0458 458 pair_query0458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair0458 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0276 pair0458 4 18 7 17 0 0 0 0 0 pair_query0276.permutations pair_query0458.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0276 pair0458 276 458 142 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0276 pair_query0458 holo_map142 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7
    17 18 128 1 1 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 17 7 18 14 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query0487 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 7 17 4 14 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1213 ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 7 4 128 1 24 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0971 (by decide +kernel) )) scalar065_10)

theorem coefficient_0276_0637 :
    rowColumnCheck integerGrams directData pair0276 637 = true :=
  row_decoded_column integerGrams directData pair0276 pair0637 637 pair_query0637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair0637 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0276 pair0637 4 18 10 22 0 0 0 0 0 pair_query0276.permutations pair_query0637.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0276 pair0637 276 637 142 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0276 pair_query0637 holo_map142 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 22
    18 200 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 10 18 70 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query0688 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 10 22 4 70 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1216 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 10 4 200 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0674 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

theorem coefficient_0276_0854 :
    rowColumnCheck integerGrams directData pair0276 854 = true :=
  row_decoded_column integerGrams directData pair0276 pair0854 854 pair_query0854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair0854 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0276 pair0854 4 18 14 21 0 0 0 0 0 pair_query0276.permutations pair_query0854.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0276 pair0854 276 854 142 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0276 pair_query0854 holo_map142 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 21
    18 204 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 14 18 66 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query0956 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 14 21 4 66 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1220 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 14 4 204 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1227 ordered_query0942 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0276_1384 :
    rowColumnCheck integerGrams directData pair0276 1384 = true :=
  row_decoded_column integerGrams directData pair0276 pair1384 1384 pair_query1384.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair1384 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0276 pair1384 4 18 25 34 0 0 0 0 0 pair_query0276.permutations pair_query1384.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0276 pair1384 276 1384 142 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0276 pair_query1384 holo_map142 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 25
    34 18 174 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 25 18 32 1 4 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25 34 4 32 1 32 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 34 25 4 174 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1240 ordered_query1679 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0276_1463 :
    rowColumnCheck integerGrams directData pair0276 1463 = true :=
  row_decoded_column integerGrams directData pair0276 pair1463 1463 pair_query1463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0276 pair1463 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0276 pair1463 4 18 27 32 0 0 0 0 0 pair_query0276.permutations pair_query1463.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0276 pair1463 276 1463 142 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0276 pair_query1463 holo_map142 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27
    32 18 34 1 4 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 32 27 18 172 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 27 32 4 172 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1233 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 32 27 4 34 1 22 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1238 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )) scalar065_10)

theorem coefficient_0277_0215 :
    rowColumnCheck integerGrams directData pair0277 215 = true :=
  row_decoded_column integerGrams directData pair0277 pair0215 215 pair_query0215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair0215 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0277
    pair0215 4 19 3 20 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0277.permutations pair_query0215.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0277 pair0215 277 215 134 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0277 pair_query0215 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 20 19 132 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 3 19 2 1 4 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0288 ordered_query0220 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 3 20 4 2 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1276
    ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 3 4 132 2 2 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0277_0277 :
    rowColumnCheck integerGrams directData pair0277 277 = true :=
  row_decoded_column integerGrams directData pair0277 pair0277 277 pair_query0277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair0277 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0277 pair0277 4 19 4 19 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0277.permutations
    pair_query0277.permutations (row_hnum_of_cached_queries integerGrams directData pair0277 pair0277 277 277 134 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0277
    pair_query0277 holo_map134 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 19 19 0 0 4 19 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0287 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 19 4 19 134 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0287 ordered_query0287 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 4 19 4 134 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1277 ordered_query1277 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    19 4 4 0 0 19 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1292 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1277 (by decide +kernel) )) scalar030_06)

theorem coefficient_0277_0338 :
    rowColumnCheck integerGrams directData pair0277 338 = true :=
  row_decoded_column integerGrams directData pair0277 pair0338 338 pair_query0338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair0338 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0277 pair0338 4 19 5 18 0 0 0 0 0 pair_query0277.permutations pair_query0338.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0277 pair0338 277 338 134 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0277 pair_query0338 holo_map134 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    18 19 8 1 1 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0064 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 18 5 19 142 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0286 ordered_query0354 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 5 18 4 142 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1278 ordered_query1210 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 18 5 4 8 1 34 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1291 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1371 (by decide +kernel) )) scalar065_10)

theorem coefficient_0277_0398 :
    rowColumnCheck integerGrams directData pair0277 398 = true :=
  row_decoded_column integerGrams directData pair0277 pair0398 398 pair_query0398.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair0398 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0277 pair0398 4 19 6 17 0 0 0 0 0 pair_query0277.permutations pair_query0398.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0277 pair0398 277 398 134 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0277 pair_query0398 holo_map134 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6
    17 19 136 1 1 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0064 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 17 6 19 14 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0285 ordered_query0421 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 6 17 4 14 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1279 ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 6 4 136 1 34 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1290 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1371 (by decide +kernel) )) scalar065_10)

theorem coefficient_0277_0457 :
    rowColumnCheck integerGrams directData pair0277 457 = true :=
  row_decoded_column integerGrams directData pair0277 pair0457 457 pair_query0457.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair0457 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0277
    pair0457 4 19 7 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0277.permutations pair_query0457.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0277 pair0457 277 457 134 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0277 pair_query0457 holo_map134
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 16 19 128 1 1 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0275 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 7 19 6 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0284 ordered_query0488 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 19 7 16 4 6 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1280 ordered_query1076 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 7 4 128 1 14 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1289 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0571 (by decide +kernel) )) scalar030_03)

theorem coefficient_0277_0693 :
    rowColumnCheck integerGrams directData pair0277 693 = true :=
  row_decoded_column integerGrams directData pair0277 pair0693 693 pair_query0693.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair0693 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0277 pair0693 4 19 11 22 0 0 0 0 0 pair_query0277.permutations pair_query0693.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0277 pair0693 277 693 134 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0277 pair_query0693 holo_map134 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 22
    19 192 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 11 19 70 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query0756 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 11 22 4 70 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1284 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 11 4 192 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1295 ordered_query0741 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )) scalar065_10)

theorem coefficient_0277_0906 :
    rowColumnCheck integerGrams directData pair0277 906 = true :=
  row_decoded_column integerGrams directData pair0277 pair0906 906 pair_query0906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair0906 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0277 pair0906 4 19 15 21 0 0 0 0 0 pair_query0277.permutations pair_query0906.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0277 pair0906 277 906 134 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0277 pair_query0906 holo_map134 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15 21
    19 196 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 15 19 66 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query1024 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 15 21 4 66 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1288 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 15 4 196 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1294 ordered_query1009 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0277_1425 :
    rowColumnCheck integerGrams directData pair0277 1425 = true :=
  row_decoded_column integerGrams directData pair0277 pair1425 1425 pair_query1425.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair1425 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0277 pair1425 4 19 26 34 0 0 0 0 0 pair_query0277.permutations pair_query1425.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0277 pair1425 277 1425 134 3 1 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0277 pair_query1425 holo_map134 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 26
    34 19 166 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query2297 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 34 26 19 32 1 4 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query1761 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 26 34 4 32 1 33 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1299 ordered_query2282
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 34 26 4 166 3 14 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1307 ordered_query1746 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0277_1464 :
    rowColumnCheck integerGrams directData pair0277 1464 = true :=
  row_decoded_column integerGrams directData pair0277 pair1464 1464 pair_query1464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0277 pair1464 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0277 pair1464 4 19 27 33 0 0 0 0 0 pair_query0277.permutations pair_query1464.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0277 pair1464 277 1464 134 3 1 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0277 pair_query1464 holo_map134 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27
    33 19 34 1 4 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query2230 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 33 27 19 164 3 1 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query1828 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 27 33 4 164 3 16 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1300 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 33 27 4 34 1 23 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1306 ordered_query1813
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_0016 :
    rowColumnCheck integerGrams directData pair0278 16 = true :=
  row_decoded_column integerGrams directData pair0278 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair0016 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0278 pair0016 4 20 0 16 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0278.permutations
    pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData pair0278 pair0016 278 16 2 1 4 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0278
    pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 16 20 4 1 10 4 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    16 0 20 6 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0284 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 16 4 6 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1340
    ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 0 4 4 1 14 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1356 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0560
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0278_0083 :
    rowColumnCheck integerGrams directData pair0278 83 = true :=
  row_decoded_column integerGrams directData pair0278 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair0083 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278
    pair0083 4 20 1 17 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0278.permutations pair_query0083.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0278 pair0083 278 83 2 1 4 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0278 pair_query0083 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 17 20 12 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 17 1 20 14 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0285 ordered_query0087 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 20 1 17 4 14 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1341 ordered_query1143 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 1 4 12 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1357 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_0278_0149 :
    rowColumnCheck integerGrams directData pair0278 149 = true :=
  row_decoded_column integerGrams directData pair0278 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair0149 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278
    pair0149 4 20 2 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0278.permutations pair_query0149.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0278 pair0149 278 149 2 1 4 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0278 pair_query0149 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 18 20 140 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 18 2 20 142 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0286 ordered_query0154 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 20 2 18 4 142 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1342 ordered_query1210 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 2 4 140 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1358 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_0278_0214 :
    rowColumnCheck integerGrams directData pair0278 214 = true :=
  row_decoded_column integerGrams directData pair0278 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair0214 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278
    pair0214 4 20 3 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0278.permutations pair_query0214.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0278 pair0214 278 214 2 1 4 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0278 pair_query0214 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 19 20 132 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 19 3 20 134 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0287 ordered_query0221 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 20 3 19 4 134 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1343 ordered_query1277 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 3 4 132 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1359 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_0278_0278 :
    rowColumnCheck integerGrams directData pair0278 278 = true :=
  row_decoded_column integerGrams directData pair0278 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair0278 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0278 pair0278 4 20 4 20 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0278.permutations
    pair_query0278.permutations (row_hnum_of_cached_queries integerGrams directData pair0278 pair0278 278 278 2 1 4 4 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0278
    pair_query0278 holo_map002 holo_dim1 holo_nums1 entry_holo1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 20 20 0 0 4 20 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0288 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 20 4 20 2 1 4 4 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0288 ordered_query0288 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 20 4 2 1 14 14 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query1344 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 20 4 4 0 0 20 4 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1360 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1344 (by decide +kernel) )) scalar057_06)

theorem coefficient_0278_0521 :
    rowColumnCheck integerGrams directData pair0278 521 = true :=
  row_decoded_column integerGrams directData pair0278 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair0521 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0278 pair0521 4 20 8 21 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0278.permutations
    pair_query0521.permutations (row_hnum_of_cached_queries integerGrams directData pair0278 pair0521 278 521 2 1 4 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0278
    pair_query0521 holo_map002 holo_dim1 holo_nums1 entry_holo1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 21 20 64 1 30 24 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0276 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1224 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 21 8 20 66 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0289 ordered_query0556 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8 21 4 66 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1348 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 21 8 4 64 1 34 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1361 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1380 (by decide +kernel) )) scalar057_01)

theorem coefficient_0278_0748 :
    rowColumnCheck integerGrams directData pair0278 748 = true :=
  row_decoded_column integerGrams directData pair0278 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair0748 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0278 pair0748 4 20 12 22 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0278.permutations
    pair_query0748.permutations (row_hnum_of_cached_queries integerGrams directData pair0278 pair0748 278 748 2 1 4 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0278
    pair_query0748 holo_map002 holo_dim1 holo_nums1 entry_holo1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 22 20 68 1 20 34 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0280 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0834 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 22 12 20 70 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0290 ordered_query0824 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12 22 4 70 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1352 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 22 12 4 68 1 24 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1362 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0990 (by decide +kernel) )) scalar057_01)

theorem coefficient_0278_1295 :
    rowColumnCheck integerGrams directData pair0278 1295 = true :=
  row_decoded_column integerGrams directData pair0278 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair1295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair1295 4 20 23 30 0 0 0 0 0 pair_query0278.permutations pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair1295 278 1295 2 1 4 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23
    30 20 38 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0291 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 30 23 20 36 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0298 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 23 30 4 36 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query2014
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 30 23 4 38 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1370 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_1339 :
    rowColumnCheck integerGrams directData pair0278 1339 = true :=
  row_decoded_column integerGrams directData pair0278 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair1339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair1339 4 20 24 31 0 0 0 0 0 pair_query0278.permutations pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair1339 278 1339 2 1 4 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 24
    31 20 46 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0292 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 31 24 20 44 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0299 ordered_query1628 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 24 31 4 44 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1364 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 31 24 4 46 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1371 ordered_query1612 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_1382 :
    rowColumnCheck integerGrams directData pair0278 1382 = true :=
  row_decoded_column integerGrams directData pair0278 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair1382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair1382 4 20 25 32 0 0 0 0 0 pair_query0278.permutations pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair1382 278 1382 2 1 4 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 25
    32 20 174 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0293 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 32 25 20 172 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0300 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 25 32 4 172 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1365 ordered_query2148 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 32 25 4 174 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1372 ordered_query1679 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0278_1424 :
    rowColumnCheck integerGrams directData pair0278 1424 = true :=
  row_decoded_column integerGrams directData pair0278 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0278 pair1424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0278 pair1424 4 20 26 33 0 0 0 0 0 pair_query0278.permutations pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0278 pair1424 278 1424 2 1 4 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0278 pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 26
    33 20 166 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0294 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 33 26 20 164 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0301 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26 33 4 164 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1366 ordered_query2215 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 33 26 4 166 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1373 ordered_query1746 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
