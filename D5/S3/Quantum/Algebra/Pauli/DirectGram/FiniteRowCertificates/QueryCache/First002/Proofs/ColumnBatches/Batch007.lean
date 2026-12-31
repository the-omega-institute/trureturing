/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch007.coefficient_0164_1851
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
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

theorem coefficient_0164_1851 :
    rowColumnCheck integerGrams directData pair0164 1851 = true :=
  row_decoded_column integerGrams directData pair0164 pair1851 1851 pair_query1851.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair1851 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair1851 2 33 38 46 0 0 0 0 0 pair_query0164.permutations pair_query1851.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair1851 164 1851 40 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query1851 holo_map040 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38
    46 33 129 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query3115 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 46 38 33 169 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query2579 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 38 46 2 169 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2249 ordered_query3084
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 46 38 2 129 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2257 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_2096 :
    rowColumnCheck integerGrams directData pair0164 2096 = true :=
  row_decoded_column integerGrams directData pair0164 pair2096 2096 pair_query2096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair2096 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair2096 2 33 48 56 0 0 0 0 0 pair_query0164.permutations pair_query2096.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair2096 164 2096 40 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query2096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48
    56 33 145 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query3785 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 48 33 185 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query3249 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 48 56 2 185 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2259 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 56 48 2 145 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2267 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_2241 :
    rowColumnCheck integerGrams directData pair0164 2241 = true :=
  row_decoded_column integerGrams directData pair0164 pair2241 2241 pair_query2241.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair2241 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair2241 2 33 58 66 0 0 0 0 0 pair_query0164.permutations pair_query2241.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair2241 164 2241 40 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query2241 holo_map040 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58
    66 33 144 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query4455 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 58 33 184 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query3919 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 58 66 2 184 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2269 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 66 58 2 144 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2277 ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0165_0165 :
    rowColumnCheck integerGrams directData pair0165 165 = true :=
  row_decoded_column integerGrams directData pair0165 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0165 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0165 pair0165 2 34 2 34 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0165.permutations
    pair_query0165.permutations (row_hnum_of_cached_queries integerGrams directData pair0165 pair0165 165 165 172 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0165
    pair_query0165 holo_map172 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 34 34 0 0 2 34 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0168 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 34 2 34 172 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0168 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 34 2 172 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2280 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    34 2 2 0 0 34 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2312 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2280 (by decide +kernel) )) scalar030_06)

theorem coefficient_0165_0290 :
    rowColumnCheck integerGrams directData pair0165 290 = true :=
  row_decoded_column integerGrams directData pair0165 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0290 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0165
    pair0290 2 34 4 32 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0165.permutations pair_query0290.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0165 pair0290 165 290 172 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0290 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 32 34 140 2 1 4 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 4 34 32 1 2 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0166 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 4 32 2 32 1 14 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2282
    ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 4 2 140 2 13 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2310 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0165_0353 :
    rowColumnCheck integerGrams directData pair0165 353 = true :=
  row_decoded_column integerGrams directData pair0165 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0353 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0165 pair0353 2 34 5 33 0 0 0 0 0 pair_query0165.permutations pair_query0353.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0165 pair0353 165 353 172 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0353 holo_map172 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5
    33 34 132 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 5 34 40 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query0369 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 5 33 2 40 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2283 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 5 2 132 2 13 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2311 ordered_query0337 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0165_0411 :
    rowColumnCheck integerGrams directData pair0165 411 = true :=
  row_decoded_column integerGrams directData pair0165 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0411 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0165
    pair0411 2 34 6 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0165.permutations pair_query0411.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0165 pair0411 165 411 172 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0411 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 30 34 4 1 2 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0140
    ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 6 34 168 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0164 ordered_query0436 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 6 30 2 168 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2284
    ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 6 2 4 1 16 12 40 1
    1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2308 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0165_0472 :
    rowColumnCheck integerGrams directData pair0165 472 = true :=
  row_decoded_column integerGrams directData pair0165 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0472 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0165 pair0472 2 34 7 31 0 0 0 0 0 pair_query0165.permutations pair_query0472.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0165 pair0472 165 472 172 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0472 holo_map172 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    31 34 12 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 31 7 34 160 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query0503 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 7 31 2 160 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2285 ordered_query2079 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 7 2 12 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2309
    ordered_query0471 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0165_0651 :
    rowColumnCheck integerGrams directData pair0165 651 = true :=
  row_decoded_column integerGrams directData pair0165 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0651 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0165 pair0651 2 34 10 36 0 0 0 0 0 pair_query0165.permutations pair_query0651.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0165 pair0651 165 651 172 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0651 holo_map172 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 36
    34 68 1 2 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 36 10 34 232 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 36 2 232 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2288 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 10 2 68 1 26 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2314 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0165_0868 :
    rowColumnCheck integerGrams directData pair0165 868 = true :=
  row_decoded_column integerGrams directData pair0165 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0868 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0165 pair0868 2 34 14 35 0 0 0 0 0 pair_query0165.permutations pair_query0868.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0165 pair0868 165 868 172 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0868 holo_map172 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 35
    34 64 1 2 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 35 14 34 236 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query0972 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 14 35 2 236 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2292 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 14 2 64 1 36 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2313 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) )) scalar065_10)

theorem coefficient_0165_1062 :
    rowColumnCheck integerGrams directData pair0165 1062 = true :=
  row_decoded_column integerGrams directData pair0165 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair1062 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0165 pair1062 2 34 18 27 0 0 0 0 0 pair_query0165.permutations pair_query1062.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0165 pair1062 165 1062 172 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0165 pair_query1062 holo_map172 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 27 34 2 1 2 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 27 18 34 174 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 27 2 174 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2296 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 27 18 2 2 1 34 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2305 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0165_1155 :
    rowColumnCheck integerGrams directData pair0165 1155 = true :=
  row_decoded_column integerGrams directData pair0165 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair1155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0165 pair1155 2 34 20 25 0 0 0 0 0 pair_query0165.permutations pair_query1155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0165 pair1155 165 1155 172 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0165 pair_query1155 holo_map172 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    20 25 34 142 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 25 20 34 34 1 2 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 20 25 2 34 1 34 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2298 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 20 2 142 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2303 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0166_0166 :
    rowColumnCheck integerGrams directData pair0166 166 = true :=
  row_decoded_column integerGrams directData pair0166 pair0166 166 pair_query0166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0166 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0166 pair0166 2 35 2 35 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0166.permutations
    pair_query0166.permutations (row_hnum_of_cached_queries integerGrams directData pair0166 pair0166 166 166 236 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0166
    pair_query0166 holo_map236 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 35 35 0 0 2 35 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0169 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 35 2 35 236 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0169 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 2 35 2 236 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2347 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    35 2 2 0 0 35 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2380 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2347 (by decide +kernel) )) scalar030_06)

theorem coefficient_0166_0417 :
    rowColumnCheck integerGrams directData pair0166 417 = true :=
  row_decoded_column integerGrams directData pair0166 pair0417 417 pair_query0417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0417 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0166 pair0417 2 35 6 36 0 0 0 0 0 pair_query0166.permutations pair_query0417.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0166 pair0417 166 417 236 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0417 holo_map236 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    36 35 4 1 2 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 36 6 35 232 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 36 2 232 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2351 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 6 2 4 1 26 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0166_0532 :
    rowColumnCheck integerGrams directData pair0166 532 = true :=
  row_decoded_column integerGrams directData pair0166 pair0532 532 pair_query0532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0532 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0166
    pair0532 2 35 8 32 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0166.permutations pair_query0532.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0166 pair0532 166 532 236 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0532 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 32 35 204 2 1 4 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 8 35 32 1 2 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0166 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 32 2 32 1 15 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2353
    ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 8 2 204 2 13 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2377 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0166_0591 :
    rowColumnCheck integerGrams directData pair0166 591 = true :=
  row_decoded_column integerGrams directData pair0166 pair0591 591 pair_query0591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0591 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0166 pair0591 2 35 9 33 0 0 0 0 0 pair_query0166.permutations pair_query0591.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0166 pair0591 166 591 236 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0591 holo_map236 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9
    33 35 196 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 9 35 40 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 33 2 40 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2354 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 9 2 196 2 13 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2378 ordered_query0605 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0166_0645 :
    rowColumnCheck integerGrams directData pair0166 645 = true :=
  row_decoded_column integerGrams directData pair0166 pair0645 645 pair_query0645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0645 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0166
    pair0645 2 35 10 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0166.permutations pair_query0645.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0166 pair0645 166 645 236 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0645 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 30 35 68 1 2 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0144 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 10 35 168 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0164 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 30 2 168 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2355
    ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 10 2 68 1 16 12 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2375 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0166_0702 :
    rowColumnCheck integerGrams directData pair0166 702 = true :=
  row_decoded_column integerGrams directData pair0166 pair0702 702 pair_query0702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0702 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0166 pair0702 2 35 11 31 0 0 0 0 0 pair_query0166.permutations pair_query0702.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0166 pair0702 166 702 236 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0702 holo_map236 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11
    31 35 76 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 31 11 35 160 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 31 2 160 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2356 ordered_query2079 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 11 2 76 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2376
    ordered_query0739 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0166_0867 :
    rowColumnCheck integerGrams directData pair0166 867 = true :=
  row_decoded_column integerGrams directData pair0166 pair0867 867 pair_query0867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0867 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0166 pair0867 2 35 14 34 0 0 0 0 0 pair_query0166.permutations pair_query0867.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0166 pair0867 166 867 236 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0867 holo_map236 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14
    34 35 64 1 2 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 14 35 172 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 34 2 172 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2359 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 14 2 64 1 26 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0166_1063 :
    rowColumnCheck integerGrams directData pair0166 1063 = true :=
  row_decoded_column integerGrams directData pair0166 pair1063 1063 pair_query1063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair1063 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0166 pair1063 2 35 18 28 0 0 0 0 0 pair_query0166.permutations pair_query1063.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0166 pair1063 166 1063 236 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0166 pair_query1063 holo_map236 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 28 35 2 1 2 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 28 18 35 238 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query1241 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 18 28 2 238 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2363 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 18 2 2 1 35 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2373 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0166_1201 :
    rowColumnCheck integerGrams directData pair0166 1201 = true :=
  row_decoded_column integerGrams directData pair0166 pair1201 1201 pair_query1201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair1201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0166 pair1201 2 35 21 25 0 0 0 0 0 pair_query0166.permutations pair_query1201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0166 pair1201 166 1201 236 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0166 pair_query1201 holo_map236 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    21 25 35 206 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 25 21 35 34 1 2 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 25 2 34 1 35 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2366 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 21 2 206 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2370 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0167_0167 :
    rowColumnCheck integerGrams directData pair0167 167 = true :=
  row_decoded_column integerGrams directData pair0167 pair0167 167 pair_query0167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0167 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0167 pair0167 2 36 2 36 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0167.permutations
    pair_query0167.permutations (row_hnum_of_cached_queries integerGrams directData pair0167 pair0167 167 167 232 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0167
    pair_query0167 holo_map232 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 36 36 0 0 2 36 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0170 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 36 2 36 232 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0170 ordered_query0170 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 2 36 2 232 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2414 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    36 2 2 0 0 36 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2448 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2414 (by decide +kernel) )) scalar030_06)

theorem coefficient_0167_0416 :
    rowColumnCheck integerGrams directData pair0167 416 = true :=
  row_decoded_column integerGrams directData pair0167 pair0416 416 pair_query0416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0416 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0167 pair0416 2 36 6 35 0 0 0 0 0 pair_query0167.permutations pair_query0416.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0167 pair0416 167 416 232 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0416 holo_map232 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    35 36 4 1 2 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 35 6 36 236 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query0438 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 6 35 2 236 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2418 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 6 2 4 1 36 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2447 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) )) scalar065_10)

theorem coefficient_0167_0649 :
    rowColumnCheck integerGrams directData pair0167 649 = true :=
  row_decoded_column integerGrams directData pair0167 pair0649 649 pair_query0649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0649 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0167 pair0649 2 36 10 34 0 0 0 0 0 pair_query0167.permutations pair_query0649.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0167 pair0649 167 649 232 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0649 holo_map232 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10
    34 36 68 1 2 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 10 36 172 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query0706 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 10 34 2 172 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2422 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 10 2 68 1 36 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2446 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) )) scalar065_10)

theorem coefficient_0167_0758 :
    rowColumnCheck integerGrams directData pair0167 758 = true :=
  row_decoded_column integerGrams directData pair0167 pair0758 758 pair_query0758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0758 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0167
    pair0758 2 36 12 32 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0167.permutations pair_query0758.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0167 pair0758 167 758 232 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0758 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 32 36 200 2 1 4 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 12 36 32 1 2 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0166 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 32 2 32 1 16 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2424
    ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 12 2 200 2 13 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2444 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0167_0813 :
    rowColumnCheck integerGrams directData pair0167 813 = true :=
  row_decoded_column integerGrams directData pair0167 pair0813 813 pair_query0813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0813 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0167 pair0813 2 36 13 33 0 0 0 0 0 pair_query0167.permutations pair_query0813.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0167 pair0813 167 813 232 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0813 holo_map232 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13
    33 36 192 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 13 36 40 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query0907 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 13 33 2 40 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2425 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 13 2 192 2 13 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2445 ordered_query0873 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0167_0863 :
    rowColumnCheck integerGrams directData pair0167 863 = true :=
  row_decoded_column integerGrams directData pair0167 pair0863 863 pair_query0863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0863 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0167
    pair0863 2 36 14 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0167.permutations pair_query0863.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0167 pair0863 167 863 232 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0863 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 30 36 64 1 2 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0148 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 14 36 168 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0164 ordered_query0974 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 14 30 2 168 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2426
    ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 14 2 64 1 16 12 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2442 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0167_0916 :
    rowColumnCheck integerGrams directData pair0167 916 = true :=
  row_decoded_column integerGrams directData pair0167 pair0916 916 pair_query0916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0916 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0167 pair0916 2 36 15 31 0 0 0 0 0 pair_query0167.permutations pair_query0916.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0167 pair0916 167 916 232 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0916 holo_map232 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 15
    31 36 72 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 31 15 36 160 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query1041 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 15 31 2 160 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2427 ordered_query2079 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 15 2 72 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2443
    ordered_query1007 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0167_1064 :
    rowColumnCheck integerGrams directData pair0167 1064 = true :=
  row_decoded_column integerGrams directData pair0167 pair1064 1064 pair_query1064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair1064 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0167 pair1064 2 36 18 29 0 0 0 0 0 pair_query0167.permutations pair_query1064.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0167 pair1064 167 1064 232 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0167 pair_query1064 holo_map232 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 29 36 2 1 2 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 29 18 36 234 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query1242 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 18 29 2 234 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2430 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 18 2 2 1 36 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2441 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) )) scalar065_10)

theorem coefficient_0167_1246 :
    rowColumnCheck integerGrams directData pair0167 1246 = true :=
  row_decoded_column integerGrams directData pair0167 pair1246 1246 pair_query1246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair1246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0167 pair1246 2 36 22 25 0 0 0 0 0 pair_query0167.permutations pair_query1246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0167 pair1246 167 1246 232 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0167 pair_query1246 holo_map232 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    22 25 36 202 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 25 22 36 34 1 2 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query1510 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 25 2 34 1 36 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2434 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 22 2 202 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2437 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0168_0039 :
    rowColumnCheck integerGrams directData pair0168 39 = true :=
  row_decoded_column integerGrams directData pair0168 pair0039 39 pair_query0039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0039 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0168 pair0039 2 37 0 39 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0168.permutations
    pair_query0039.permutations (row_hnum_of_cached_queries integerGrams directData pair0168 pair0039 168 39 137 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0168
    pair_query0039 holo_map137 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 39 37 136 1 10 17 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 0 37 1 1 2 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0173 ordered_query0037 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 39 2 1 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 39 0 2 136 1 7 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2518 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0280 (by decide +kernel) )) scalar030_05)

theorem coefficient_0168_0106 :
    rowColumnCheck integerGrams directData pair0168 106 = true :=
  row_decoded_column integerGrams directData pair0168 pair0106 106 pair_query0106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0168 pair0106 2 37 1 40 0 0 0 0 0 pair_query0168.permutations pair_query0106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0168 pair0106 168 106 137 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0106 holo_map137 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    40 37 128 1 20 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0817 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 40 1 37 9 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 1 40 2 9 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2480 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 1 2 128 1 7 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0310 (by decide +kernel) )) scalar065_10)

theorem coefficient_0168_0168 :
    rowColumnCheck integerGrams directData pair0168 168 = true :=
  row_decoded_column integerGrams directData pair0168 pair0168 168 pair_query0168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0168 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0168
    pair0168 2 37 2 37 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0168.permutations pair_query0168.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0168 pair0168 168 168 137 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0168 holo_map137 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 37 37 0 0 2 37 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 2 37 137 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0171 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 2 37 2 137 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2481 ordered_query2481
    mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 2 2 0 0 37 2 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2516 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2481 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0168_0233 :
    rowColumnCheck integerGrams directData pair0168 233 = true :=
  row_decoded_column integerGrams directData pair0168 pair0233 233 pair_query0233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0233 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0168 pair0233 2 37 3 38 0 0 0 0 0 pair_query0168.permutations pair_query0233.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0168 pair0233 168 233 137 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0233 holo_map137 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    38 37 8 1 20 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0817 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 38 3 37 129 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 3 38 2 129 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2482 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 3 2 8 1 7 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0310 (by decide +kernel) )) scalar065_10)

theorem coefficient_0168_0422 :
    rowColumnCheck integerGrams directData pair0168 422 = true :=
  row_decoded_column integerGrams directData pair0168 pair0422 422 pair_query0422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0422 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0168 pair0422 2 37 6 41 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0168.permutations
    pair_query0422.permutations (row_hnum_of_cached_queries integerGrams directData pair0168 pair0422 168 422 137 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0168
    pair_query0422 holo_map137 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 41 37 4 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0140 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    41 6 37 141 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0175 ordered_query0439 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 6 41 2 141 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2485
    ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 6 2 4 1 7 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0292
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0168_0657 :
    rowColumnCheck integerGrams directData pair0168 657 = true :=
  row_decoded_column integerGrams directData pair0168 pair0657 657 pair_query0657.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0657 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0168 pair0657 2 37 10 42 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0168.permutations
    pair_query0657.permutations (row_hnum_of_cached_queries integerGrams directData pair0168 pair0657 168 657 137 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0168
    pair_query0657 holo_map137 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 42 37 68 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0144 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    42 10 37 205 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0176 ordered_query0707 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 10 42 2 205 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2489
    ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 10 2 68 1 7 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0292
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0168_0876 :
    rowColumnCheck integerGrams directData pair0168 876 = true :=
  row_decoded_column integerGrams directData pair0168 pair0876 876 pair_query0876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0876 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0168 pair0876 2 37 14 43 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0168.permutations
    pair_query0876.permutations (row_hnum_of_cached_queries integerGrams directData pair0168 pair0876 168 876 137 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0168
    pair_query0876 holo_map137 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 43 37 64 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0148 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    43 14 37 201 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0177 ordered_query0975 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 14 43 2 201 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2493
    ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 14 2 64 1 7 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0292
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0168_1079 :
    rowColumnCheck integerGrams directData pair0168 1079 = true :=
  row_decoded_column integerGrams directData pair0168 pair1079 1079 pair_query1079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1079 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0168 pair1079 2 37 18 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0168.permutations
    pair_query1079.permutations (row_hnum_of_cached_queries integerGrams directData pair0168 pair1079 168 1079 137 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0168
    pair_query1079 holo_map137 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 44 37 2 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0152 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 44 18 37 139 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0178 ordered_query1243 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 18 44 2 139 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2497 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    44 18 2 2 1 7 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2523 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0292 (by decide +kernel) )) scalar063_03)

theorem coefficient_0168_1395 :
    rowColumnCheck integerGrams directData pair0168 1395 = true :=
  row_decoded_column integerGrams directData pair0168 pair1395 1395 pair_query1395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1395 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0168 pair1395 2 37 25 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0168.permutations
    pair_query1395.permutations (row_hnum_of_cached_queries integerGrams directData pair0168 pair1395 168 1395 137 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0168
    pair_query1395 holo_map137 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 45 37 34 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0159 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 45 25 37 171 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0179 ordered_query1712 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 25 45 2 171 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2504 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    45 25 2 34 1 7 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2524 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0292 (by decide +kernel) )) scalar063_03)

theorem coefficient_0168_1662 :
    rowColumnCheck integerGrams directData pair0168 1662 = true :=
  row_decoded_column integerGrams directData pair0168 pair1662 1662 pair_query1662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1662 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0168 pair1662 2 37 32 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0168.permutations
    pair_query1662.permutations (row_hnum_of_cached_queries integerGrams directData pair0168 pair1662 168 1662 137 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0168
    pair_query1662 holo_map137 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 46 37 32 1 2 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0166 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 46 32 37 169 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0180 ordered_query2181 First066Data.first066_mixed_map169
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 32 46 2 169 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2511 ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 46 32 2 32 1 7 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2525 ordered_query2146 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0292 (by decide +kernel) )) scalar063_03)

theorem coefficient_0168_2080 :
    rowColumnCheck integerGrams directData pair0168 2080 = true :=
  row_decoded_column integerGrams directData pair0168 pair2080 2080 pair_query2080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0168 pair2080 2 37 47 59 0 0 0 0 0 pair_query0168.permutations pair_query2080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0168 pair2080 168 2080 137 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2080 holo_map137 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47
    59 37 153 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0181 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 47 37 16 1 2 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 59 2 16 1 30 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2526 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 59 47 2 153 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2538 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0168_2100 :
    rowColumnCheck integerGrams directData pair0168 2100 = true :=
  row_decoded_column integerGrams directData pair0168 pair2100 2100 pair_query2100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2100 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0168
    pair2100 2 37 48 60 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0168.permutations pair_query2100.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0168 pair2100 168 2100 137 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2100 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48 60 37 145 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0182 ordered_query4057 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 60 48 37 24 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0194 ordered_query3253 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 48 60 2 24 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2527
    ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 60 48 2 145 2 20 19
    28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2539 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0168_2115 :
    rowColumnCheck integerGrams directData pair0168 2115 = true :=
  row_decoded_column integerGrams directData pair0168 pair2115 2115 pair_query2115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0168 pair2115 2 37 49 57 0 0 0 0 0 pair_query0168.permutations pair_query2115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0168 pair2115 168 2115 137 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2115 holo_map137 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    57 37 17 1 2 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 57 49 37 152 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0191 ordered_query3320 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 49 57 2 152 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2528 ordered_query3821
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 49 2 17 1 20 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2536 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) )) scalar065_10)

theorem coefficient_0168_2133 :
    rowColumnCheck integerGrams directData pair0168 2133 = true :=
  row_decoded_column integerGrams directData pair0168 pair2133 2133 pair_query2133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2133 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0168 pair2133 2 37 50 58 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0168.permutations
    pair_query2133.permutations (row_hnum_of_cached_queries integerGrams directData pair0168 pair2133 168 2133 137 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0168
    pair_query2133 holo_map137 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 50 58 37 25 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0184 ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    58 50 37 144 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0192 ordered_query3387 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 50 58 2 144 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2529 ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 58 50 2 25 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2537 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0169_0040 :
    rowColumnCheck integerGrams directData pair0169 40 = true :=
  row_decoded_column integerGrams directData pair0169 pair0040 40 pair_query0040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0040 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair0040 2 38 0 40 0 0 0 0 0 pair_query0169.permutations pair_query0040.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair0040 169 40 129 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0040 holo_map129 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0
    40 38 136 1 10 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0437 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 40 0 38 9 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query0038 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 0 40 2 9 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2546 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 0 2 136 1 27 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_0105 :
    rowColumnCheck integerGrams directData pair0169 105 = true :=
  row_decoded_column integerGrams directData pair0169 pair0105 105 pair_query0105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0105 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0169 pair0105 2 38 1 39 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0169.permutations
    pair_query0105.permutations (row_hnum_of_cached_queries integerGrams directData pair0169 pair0105 169 105 129 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0169 pair_query0105 holo_map129 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 39 38 128 1 20 27 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0827 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 39 1 38 1 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0173 ordered_query0105 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 1 39 2 1 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2547 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 38 39 1 2 128 1 37 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2585 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1510 (by decide +kernel) )) scalar030_02)

theorem coefficient_0169_0169 :
    rowColumnCheck integerGrams directData pair0169 169 = true :=
  row_decoded_column integerGrams directData pair0169 pair0169 169 pair_query0169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0169 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0169 pair0169 2 38 2 38 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0169.permutations
    pair_query0169.permutations (row_hnum_of_cached_queries integerGrams directData pair0169 pair0169 169 169 129 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0169
    pair_query0169 holo_map129 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 38 38 0 0 2 38 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0172 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 38 2 38 129 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0172 ordered_query0172 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 2 38 2 129 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2548 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    38 2 2 0 0 38 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2584 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2548 (by decide +kernel) )) scalar047_03)

theorem coefficient_0169_0232 :
    rowColumnCheck integerGrams directData pair0169 232 = true :=
  row_decoded_column integerGrams directData pair0169 pair0232 232 pair_query0232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair0232 2 38 3 37 0 0 0 0 0 pair_query0169.permutations pair_query0232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair0232 169 232 129 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0232 holo_map129 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    37 38 8 1 20 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0807 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 37 3 38 137 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0171 ordered_query0239 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 3 37 2 137 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2549 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 3 2 8 1 17 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2583 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_0482 :
    rowColumnCheck integerGrams directData pair0169 482 = true :=
  row_decoded_column integerGrams directData pair0169 pair0482 482 pair_query0482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0482 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair0482 2 38 7 41 0 0 0 0 0 pair_query0169.permutations pair_query0482.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair0482 169 482 129 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0482 holo_map129 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    41 38 12 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 41 7 38 141 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query0507 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0004
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 7 41 2 141 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2553 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 7 2 12 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_0713 :
    rowColumnCheck integerGrams directData pair0169 713 = true :=
  row_decoded_column integerGrams directData pair0169 pair0713 713 pair_query0713.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0713 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair0713 2 38 11 42 0 0 0 0 0 pair_query0169.permutations pair_query0713.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair0713 169 713 129 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0713 holo_map129 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    11 42 38 76 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 42 11 38 205 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query0775 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 11 42 2 205 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2557 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 11 2 76 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_0928 :
    rowColumnCheck integerGrams directData pair0169 928 = true :=
  row_decoded_column integerGrams directData pair0169 pair0928 928 pair_query0928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair0928 2 38 15 43 0 0 0 0 0 pair_query0169.permutations pair_query0928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair0928 169 928 129 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0928 holo_map129 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 43 38 72 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 43 15 38 201 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query1043 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 15 43 2 201 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2561 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 15 2 72 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2589 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_1127 :
    rowColumnCheck integerGrams directData pair0169 1127 = true :=
  row_decoded_column integerGrams directData pair0169 pair1127 1127 pair_query1127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair1127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair1127 2 38 19 44 0 0 0 0 0 pair_query0169.permutations pair_query1127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair1127 169 1127 129 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query1127 holo_map129 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 44 38 10 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 44 19 38 139 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query1311 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 19 44 2 139 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2565 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 19 2 10 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2590 ordered_query1275 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_1436 :
    rowColumnCheck integerGrams directData pair0169 1436 = true :=
  row_decoded_column integerGrams directData pair0169 pair1436 1436 pair_query1436.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair1436 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair1436 2 38 26 45 0 0 0 0 0 pair_query0169.permutations pair_query1436.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair1436 169 1436 129 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query1436 holo_map129 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 45 38 42 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query3053 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 45 26 38 171 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query1780 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 26 45 2 171 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2572 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 45 26 2 42 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2591 ordered_query1744 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_1696 :
    rowColumnCheck integerGrams directData pair0169 1696 = true :=
  row_decoded_column integerGrams directData pair0169 pair1696 1696 pair_query1696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair1696 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair1696 2 38 33 46 0 0 0 0 0 pair_query0169.permutations pair_query1696.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair1696 169 1696 129 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query1696 holo_map129 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 46 38 40 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query3120 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 46 33 38 169 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query2249 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 33 46 2 169 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2579 ordered_query3084
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 46 33 2 40 2 5 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2592 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_2081 :
    rowColumnCheck integerGrams directData pair0169 2081 = true :=
  row_decoded_column integerGrams directData pair0169 pair2081 2081 pair_query2081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair2081 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0169 pair2081 2 38 47 60 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0169.permutations
    pair_query2081.permutations (row_hnum_of_cached_queries integerGrams directData pair0169 pair2081 169 2081 129 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0169
    pair_query2081 holo_map129 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 60 38 153 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0181 ordered_query4058 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 47 38 24 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0194 ordered_query3187 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 47 60 2 24 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2593 ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 38 60 47 2 153 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2606 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0169_2099 :
    rowColumnCheck integerGrams directData pair0169 2099 = true :=
  row_decoded_column integerGrams directData pair0169 pair2099 2099 pair_query2099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair2099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair2099 2 38 48 59 0 0 0 0 0 pair_query0169.permutations pair_query2099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair2099 169 2099 129 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query2099 holo_map129 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 2 48 59 38 145 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query3991 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 48 38 16 1 2 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3254 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 48 59 2 16 1 31 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2594 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 59 48 2 145 2 23 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2605 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0169_2116 :
    rowColumnCheck integerGrams directData pair0169 2116 = true :=
  row_decoded_column integerGrams directData pair0169 pair2116 2116 pair_query2116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair2116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169 pair2116 2 38 49 58 0 0 0 0 0 pair_query0169.permutations pair_query2116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0169 pair2116 169 2116 129 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0169 pair_query2116 holo_map129 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 2 49 58 38 17 1 2 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query3924 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58 49 38 144 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query3321 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 49 58 2 144 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2595 ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 58
    49 2 17 1 21 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2604 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_0169_2132 :
    rowColumnCheck integerGrams directData pair0169 2132 = true :=
  row_decoded_column integerGrams directData pair0169 pair2132 2132 pair_query2132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair2132 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0169
    pair2132 2 38 50 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0169.permutations pair_query2132.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0169 pair2132 169 2132 129 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0169 pair_query2132 holo_map129
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 50 57 38 25 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0184 ordered_query3857 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 50 38 152 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0191 ordered_query3388 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 50 57 2 152 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2596
    ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 57 50 2 25 2 21 19 28
    (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2603 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0170_0037 :
    rowColumnCheck integerGrams directData pair0170 37 = true :=
  row_decoded_column integerGrams directData pair0170 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0037 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0170 pair0037 2 39 0 37 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0170.permutations
    pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData pair0170 pair0037 170 37 1 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0170
    pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 37 39 136 1 10 7 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    37 0 39 137 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0171 ordered_query0039 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 0 37 2 137 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2613
    ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 0 2 136 1 17 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2650 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0680
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0170_0104 :
    rowColumnCheck integerGrams directData pair0170 104 = true :=
  row_decoded_column integerGrams directData pair0170 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0104 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0170 pair0104 2 39 1 38 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0170.permutations
    pair_query0104.permutations (row_hnum_of_cached_queries integerGrams directData pair0170 pair0104 170 104 1 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0170
    pair_query0104 holo_map001 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 38 39 128 1 20 37 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0837 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 38 1 39 129 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0172 ordered_query0106 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 1 38 2 129 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2614 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 39 38 1 2 128 1 27 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2651 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1110 (by decide +kernel) )) scalar057_01)

theorem coefficient_0170_0170 :
    rowColumnCheck integerGrams directData pair0170 170 = true :=
  row_decoded_column integerGrams directData pair0170 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0170 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0170 pair0170 2 39 2 39 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0170.permutations
    pair_query0170.permutations (row_hnum_of_cached_queries integerGrams directData pair0170 pair0170 170 170 1 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0170
    pair_query0170 holo_map001 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 39 39 0 0 2 39 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0173 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 39 2 39 1 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0173 ordered_query0173 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 2 39 2 1 1 12 12 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2615 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 39 39 2 2 0 0 39 2 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2652 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2615 (by decide +kernel) )) scalar057_06)

theorem coefficient_0170_0235 :
    rowColumnCheck integerGrams directData pair0170 235 = true :=
  row_decoded_column integerGrams directData pair0170 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0235 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0170 pair0235 2 39 3 40 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0170.permutations
    pair_query0235.permutations (row_hnum_of_cached_queries integerGrams directData pair0170 pair0235 170 235 1 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0170
    pair_query0235 holo_map001 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 40 39 8 1 20 37 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0837 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 3 39 9 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0174 ordered_query0240 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 3 40 2 9 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2616
    ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 3 2 8 1 27 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2653 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1110
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0170_0299 :
    rowColumnCheck integerGrams directData pair0170 299 = true :=
  row_decoded_column integerGrams directData pair0170 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0299 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170
    pair0299 2 39 4 41 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0170.permutations pair_query0299.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0170 pair0299 170 299 1 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0299 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 41 39 140 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 41 4 39 141 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0175 ordered_query0307 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 39 4 41 2 141 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2617 ordered_query2749 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 4 2 140 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0170_0542 :
    rowColumnCheck integerGrams directData pair0170 542 = true :=
  row_decoded_column integerGrams directData pair0170 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0542 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170
    pair0542 2 39 8 42 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0170.permutations pair_query0542.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0170 pair0542 170 542 1 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0542 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 42 39 204 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 42 8 39 205 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0176 ordered_query0575 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 39 8 42 2 205 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2621 ordered_query2816 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 8 2 204 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0170_0769 :
    rowColumnCheck integerGrams directData pair0170 769 = true :=
  row_decoded_column integerGrams directData pair0170 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0769 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170
    pair0769 2 39 12 43 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0170.permutations pair_query0769.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0170 pair0769 170 769 1 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0769 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 43 39 200 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 43 12 39 201 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0177 ordered_query0843 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 39 12 43 2 201 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2625 ordered_query2883 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 12 2 200 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0170_0980 :
    rowColumnCheck integerGrams directData pair0170 980 = true :=
  row_decoded_column integerGrams directData pair0170 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0980 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170
    pair0980 2 39 16 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0170.permutations pair_query0980.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0170 pair0980 170 980 1 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0980 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 44 39 138 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 44 16 39 139 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0178 ordered_query1111 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 39 16 44 2 139 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2629 ordered_query2950 mixed_map139
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 16 2 138 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2657 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0170_1310 :
    rowColumnCheck integerGrams directData pair0170 1310 = true :=
  row_decoded_column integerGrams directData pair0170 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair1310 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170
    pair1310 2 39 23 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0170.permutations pair_query1310.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0170 pair1310 170 1310 1 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0170 pair_query1310 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 45 39 170 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 45 23 39 171 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0179 ordered_query1580 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 39 23 45 2 171 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2636 ordered_query3017 mixed_map171
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 23 2 170 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2658 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0170_1591 :
    rowColumnCheck integerGrams directData pair0170 1591 = true :=
  row_decoded_column integerGrams directData pair0170 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair1591 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170
    pair1591 2 39 30 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0170.permutations pair_query1591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0170 pair1591 170 1591 1 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0170 pair_query1591 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 46 39 168 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 46
    30 39 169 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0180 ordered_query2049 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 30 46 2 169 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2643 ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 46
    30 2 168 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2659 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
