/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch007.coefficient_0361_1627
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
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

theorem coefficient_0361_1627 :
    rowColumnCheck integerGrams directData pair0361 1627 = true :=
  row_decoded_column integerGrams directData pair0361 pair1627 1627 pair_query1627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair1627 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0361 pair1627 5 41 31 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0361.permutations
    pair_query1627.permutations (row_hnum_of_cached_queries integerGrams directData pair0361 pair1627 361 1627 9 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0361
    pair_query1627 holo_map009 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 31 46 41 36 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0366 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 46 31 41 45 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0381 ordered_query2118 mixed_map045 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 31 46 5 45 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2778 ordered_query3087 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    46 31 5 36 2 5 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2793 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0151 (by decide +kernel) )) scalar063_05)

theorem coefficient_0361_2079 :
    rowColumnCheck integerGrams directData pair0361 2079 = true :=
  row_decoded_column integerGrams directData pair0361 pair2079 2079 pair_query2079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair2079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0361 pair2079 5 41 47 58 0 0 0 0 0 pair_query0361.permutations pair_query2079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0361 pair2079 361 2079 9 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0361 pair_query2079 holo_map009 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 47
    58 41 29 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query3927 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 58 47 41 20 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0393 ordered_query3190 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 47 58 5 20 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2794 ordered_query3891
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 58 47 5 29 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2805 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0361_2097 :
    rowColumnCheck integerGrams directData pair0361 2097 = true :=
  row_decoded_column integerGrams directData pair0361 pair2097 2097 pair_query2097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair2097 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0361 pair2097 5 41 48 57 0 0 0 0 0 pair_query0361.permutations pair_query2097.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0361 pair2097 361 2097 9 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0361 pair_query2097 holo_map009 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48
    57 41 21 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0383 ordered_query3860 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 57 48 41 28 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0392 ordered_query3257 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 48 57 5 28 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2795 ordered_query3824 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 57 48 5 21 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2804 ordered_query3221 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0361_2118 :
    rowColumnCheck integerGrams directData pair0361 2118 = true :=
  row_decoded_column integerGrams directData pair0361 pair2118 2118 pair_query2118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair2118 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0361 pair2118 5 41 49 60 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0361.permutations
    pair_query2118.permutations (row_hnum_of_cached_queries integerGrams directData pair0361 pair2118 361 2118 9 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0361
    pair_query2118 holo_map009 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 49 60 41 149 3 4 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0384 ordered_query4061 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 60 49 41 156 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0395 ordered_query3324 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 49 60 5 156 3 17 10 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2796 ordered_query4025 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 60 49 5 149 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2807 ordered_query3288 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0361_2134 :
    rowColumnCheck integerGrams directData pair0361 2134 = true :=
  row_decoded_column integerGrams directData pair0361 pair2134 2134 pair_query2134.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0361 pair2134 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0361
    pair2134 5 41 50 59 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0361.permutations pair_query2134.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0361 pair2134 361 2134 9 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0361 pair_query2134 holo_map009 holo_dim2
    holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 50 59 41 157 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0385 ordered_query3994 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 59 50 41 148 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0394 ordered_query3391 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 50 59 5 148 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2797 ordered_query3958
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 59 50 5 157 3 15 10 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2806 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0362_0109 :
    rowColumnCheck integerGrams directData pair0362 109 = true :=
  row_decoded_column integerGrams directData pair0362 pair0109 109 pair_query0109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair0109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0362 pair0109 5 42 1 43 0 0 0 0 0 pair_query0362.permutations pair_query0109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0362 pair0109 362 109 73 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0362 pair_query0109 holo_map073 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    43 42 4 1 11 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0477 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 43 1 42 77 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0378 ordered_query0109 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 1 43 5 77 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2815 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 1 5 4 1 27 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2857 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0362_0362 :
    rowColumnCheck integerGrams directData pair0362 362 = true :=
  row_decoded_column integerGrams directData pair0362 pair0362 362 pair_query0362.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair0362 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0362
    pair0362 5 42 5 42 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0362.permutations pair_query0362.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0362 pair0362 362 362 73 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0362 pair_query0362 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 42 42 0 0 5 42 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 42 5
    42 73 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0377 ordered_query0377 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 5 42 5 73 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2819
    ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 5 5 0 0 42 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2856 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2819 (by decide +kernel) )) scalar056_13)

theorem coefficient_0362_0599 :
    rowColumnCheck integerGrams directData pair0362 599 = true :=
  row_decoded_column integerGrams directData pair0362 pair0599 599 pair_query0599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair0599 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0362
    pair0599 5 42 9 41 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0362.permutations pair_query0599.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0362 pair0599 362 599 73 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0362 pair_query0599
    holo_map073 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 41 42 64 1 31 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0344 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    41 9 42 9 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0376 ordered_query0645 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 9 41 5 9 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2823
    ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 9 5 64 1 27 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2855 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1101
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0362_0764 :
    rowColumnCheck integerGrams directData pair0362 764 = true :=
  row_decoded_column integerGrams directData pair0362 pair0764 764 pair_query0764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair0764 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0362 pair0764 5 42 12 38 0 0 0 0 0 pair_query0362.permutations pair_query0764.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0362 pair0764 362 764 73 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0362 pair_query0764 holo_map073 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12
    38 42 76 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 38 12 42 5 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0373 ordered_query0846 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 12 38 5 5 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2826 ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 12 5 76 2 14 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

theorem coefficient_0362_0817 :
    rowColumnCheck integerGrams directData pair0362 817 = true :=
  row_decoded_column integerGrams directData pair0362 pair0817 817 pair_query0817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair0817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0362 pair0817 5 42 13 37 0 0 0 0 0 pair_query0362.permutations pair_query0817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0362 pair0817 362 817 73 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0362 pair_query0817 holo_map073 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13
    37 42 68 1 21 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0847 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 37 13 42 13 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query0913 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 13 37 5 13 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2827 ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 13 5 68 1 17 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2851 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0362_0873 :
    rowColumnCheck integerGrams directData pair0362 873 = true :=
  row_decoded_column integerGrams directData pair0362 pair0873 873 pair_query0873.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair0873 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0362
    pair0873 5 42 14 40 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0362.permutations pair_query0873.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0362 pair0873 362 873 73 3 6 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0362 pair_query0873 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 40 42 196 2 23 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0349 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 40 14 42 141 3 3 6 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0375 ordered_query0980 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 14 40 5 141 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2828 ordered_query2685
    mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 14 5 196 2 14 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0418 (by decide +kernel) )) scalar056_06)

theorem coefficient_0362_0924 :
    rowColumnCheck integerGrams directData pair0362 924 = true :=
  row_decoded_column integerGrams directData pair0362 pair0924 924 pair_query0924.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair0924 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0362 pair0924 5 42 15 39 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0362.permutations
    pair_query0924.permutations (row_hnum_of_cached_queries integerGrams directData pair0362 pair0924 362 924 73 3 6 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0362
    pair_query0924 holo_map073 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 39 42 204 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    39 15 42 133 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0374 ordered_query1047 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 15 39 5 133 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2829
    ordered_query2618 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 15 5 204 2 14 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2853 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0362_2103 :
    rowColumnCheck integerGrams directData pair0362 2103 = true :=
  row_decoded_column integerGrams directData pair0362 pair2103 2103 pair_query2103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair2103 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0362
    pair2103 5 42 48 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0362.permutations pair_query2103.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0362 pair2103 362 2103 73 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0362 pair_query2103 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 63 42 21 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0383 ordered_query4263 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 63 48 42 92 3 5 14 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0398 ordered_query3258 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 48 63 5 92 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2862 ordered_query4226
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 63 48 5 21 2 22 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2877 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_0362_2178 :
    rowColumnCheck integerGrams directData pair0362 2178 = true :=
  row_decoded_column integerGrams directData pair0362 pair2178 2178 pair_query2178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0362 pair2178 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0362 pair2178 5 42 53 58 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0362.permutations
    pair_query2178.permutations (row_hnum_of_cached_queries integerGrams directData pair0362 pair2178 362 2178 73 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0362
    pair_query2178 holo_map073 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 53 58 42 93 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0388 ordered_query3928 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 58 53 42 20 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0393 ordered_query3593
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 53 58 5 20 2 26 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2867 ordered_query3891 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 58 53 5 93 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2872
    ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0363_0108 :
    rowColumnCheck integerGrams directData pair0363 108 = true :=
  row_decoded_column integerGrams directData pair0363 pair0108 108 pair_query0108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair0108 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0363 pair0108 5 43 1 42 0 0 0 0 0 pair_query0363.permutations pair_query0108.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0363 pair0108 363 108 77 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0363 pair_query0108 holo_map077 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1
    42 43 4 1 11 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0336 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0467 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 42 1 43 73 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0377 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 1 42 5 73 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2882 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 1 5 4 1 37 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2923 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1481 (by decide +kernel) )) scalar065_10)

theorem coefficient_0363_0363 :
    rowColumnCheck integerGrams directData pair0363 363 = true :=
  row_decoded_column integerGrams directData pair0363 pair0363 363 pair_query0363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair0363 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0363
    pair0363 5 43 5 43 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0363.permutations pair_query0363.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0363 pair0363 363 363 77 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0363 pair_query0363 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 43 43 0 0 5 43 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 43 5
    43 77 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0378 ordered_query0378 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 5 43 5 77 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2886
    ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 5 5 0 0 43 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2924 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2886 (by decide +kernel) )) scalar056_13)

theorem coefficient_0363_0538 :
    rowColumnCheck integerGrams directData pair0363 538 = true :=
  row_decoded_column integerGrams directData pair0363 pair0538 538 pair_query0538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair0538 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0363 pair0538 5 43 8 38 0 0 0 0 0 pair_query0363.permutations pair_query0538.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0363 pair0538 363 538 77 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0363 pair_query0538 holo_map077 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8
    38 43 72 2 25 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 38 8 43 5 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0373 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 8 38 5 5 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2889 ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 8 5 72 2 14 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0363_0595 :
    rowColumnCheck integerGrams directData pair0363 595 = true :=
  row_decoded_column integerGrams directData pair0363 pair0595 595 pair_query0595.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair0595 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0363 pair0595 5 43 9 37 0 0 0 0 0 pair_query0363.permutations pair_query0595.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0363 pair0595 363 595 77 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0363 pair_query0595 holo_map077 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9
    37 43 64 1 31 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 37 9 43 13 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query0646 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 9 37 5 13 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2890 ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 9 5 64 1 17 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2918 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0701 (by decide +kernel) )) scalar065_10)

theorem coefficient_0363_0655 :
    rowColumnCheck integerGrams directData pair0363 655 = true :=
  row_decoded_column integerGrams directData pair0363 pair0655 655 pair_query0655.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair0655 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0363 pair0655 5 43 10 40 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0363.permutations
    pair_query0655.permutations (row_hnum_of_cached_queries integerGrams directData pair0363 pair0655 363 655 77 3 5 3 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0363
    pair_query0655 holo_map077 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 40 43 192 2 27 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0345 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0761 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    40 10 43 141 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0375 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 40 5 141 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2891
    ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 10 5 192 2 14 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2921 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0414
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0363_0710 :
    rowColumnCheck integerGrams directData pair0363 710 = true :=
  row_decoded_column integerGrams directData pair0363 pair0710 710 pair_query0710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair0710 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0363
    pair0710 5 43 11 39 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0363.permutations pair_query0710.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0363 pair0710 363 710 77 3 5 4 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0363 pair_query0710 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 39 43 200 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 39 11 43 133 3 4 5 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0374 ordered_query0780 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 11 39 5 133 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2892 ordered_query2618
    mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 11 5 200 2 14 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2920 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) )) scalar056_06)

theorem coefficient_0363_0821 :
    rowColumnCheck integerGrams directData pair0363 821 = true :=
  row_decoded_column integerGrams directData pair0363 pair0821 821 pair_query0821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair0821 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0363
    pair0821 5 43 13 41 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0363.permutations pair_query0821.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0363 pair0821 363 821 77 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0363 pair_query0821
    holo_map077 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 41 43 68 1 21 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0348 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0867 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    41 13 43 9 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0376 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 41 5 9 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2894
    ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 13 5 68 1 37 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2922 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1511
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0363_2102 :
    rowColumnCheck integerGrams directData pair0363 2102 = true :=
  row_decoded_column integerGrams directData pair0363 pair2102 2102 pair_query2102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair2102 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0363 pair2102 5 43 48 62 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0363.permutations
    pair_query2102.permutations (row_hnum_of_cached_queries integerGrams directData pair0363 pair2102 363 2102 77 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0363
    pair_query2102 holo_map077 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 62 43 21 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0383 ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    62 48 43 88 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0397 ordered_query3259 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 48 62 5 88 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2929 ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    62 48 5 21 2 23 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2943 ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0655 (by decide +kernel) )) scalar056_02)

theorem coefficient_0363_2164 :
    rowColumnCheck integerGrams directData pair0363 2164 = true :=
  row_decoded_column integerGrams directData pair0363 pair2164 2164 pair_query2164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0363 pair2164 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0363
    pair2164 5 43 52 58 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0363.permutations pair_query2164.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0363 pair2164 363 2164 77 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0363 pair_query2164 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 52 58 43 89 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0387 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 58 52 43 20 2 2 22 28 1
    (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0393 ordered_query3527 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 52 58 5 20 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2933
    ordered_query3891 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 58 52 5 89 3 15 12 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2939 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0364_0364 :
    rowColumnCheck integerGrams directData pair0364 364 = true :=
  row_decoded_column integerGrams directData pair0364 pair0364 364 pair_query0364.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0364 pair0364 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0364
    pair0364 5 44 5 44 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0364.permutations pair_query0364.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0364 pair0364 364 364 15 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0364 pair_query0364 holo_map015 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 44 44 0 0 5 44 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 44 5 44 15 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0379 ordered_query0379 mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 5 44 5 15 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2953 ordered_query2953 mixed_map015
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 5 5 0 0 44 5 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2992 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2953 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0364_1027 :
    rowColumnCheck integerGrams directData pair0364 1027 = true :=
  row_decoded_column integerGrams directData pair0364 pair1027 1027 pair_query1027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0364 pair1027 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0364
    pair1027 5 44 17 41 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0364.permutations pair_query1027.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0364 pair1027 364 1027 15 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0364 pair_query1027 holo_map015
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 17 41 44 6 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0352 ordered_query2791 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 17 44 9 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0376 ordered_query1183 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 17 41 5 9 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2965 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 41 17 5 6 2 14 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2989 ordered_query1144 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0364_1168 :
    rowColumnCheck integerGrams directData pair0364 1168 = true :=
  row_decoded_column integerGrams directData pair0364 pair1168 1168 pair_query1168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0364 pair1168 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0364
    pair1168 5 44 20 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0364.permutations pair_query1168.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0364 pair1168 364 1168 15 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0364 pair_query1168 holo_map015
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 38 44 10 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0355 ordered_query2590 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 20 44 5 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0373 ordered_query1384 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 20 38 5 5 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2968 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 38 20 5 10 2 14 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2986 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0365_0365 :
    rowColumnCheck integerGrams directData pair0365 365 = true :=
  row_decoded_column integerGrams directData pair0365 pair0365 365 pair_query0365.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0365 pair0365 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0365
    pair0365 5 45 5 45 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0365.permutations pair_query0365.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0365 pair0365 365 365 47 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0365 pair_query0365 holo_map047 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 45 45 0 0 5 45 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 45 5 45 47 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0380 ordered_query0380 mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 5 45 5 47 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3020 ordered_query3020 mixed_map047
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 5 5 0 0 45 5 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3060 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3020 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0365_1349 :
    rowColumnCheck integerGrams directData pair0365 1349 = true :=
  row_decoded_column integerGrams directData pair0365 pair1349 1349 pair_query1349.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0365 pair1349 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0365
    pair1349 5 45 24 41 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0365.permutations pair_query1349.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0365 pair1349 365 1349 47 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0365 pair_query1349 holo_map047
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 24 41 45 38 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0359 ordered_query2792 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 24 45 9 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0376 ordered_query1653 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 24 41 5 9 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3039 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 41 24 5 38 2 14 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3056 ordered_query1613 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0365_1469 :
    rowColumnCheck integerGrams directData pair0365 1469 = true :=
  row_decoded_column integerGrams directData pair0365 pair1469 1469 pair_query1469.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0365 pair1469 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0365
    pair1469 5 45 27 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0365.permutations pair_query1469.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0365 pair1469 365 1469 47 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0365 pair_query1469 holo_map047
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 38 45 42 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0362 ordered_query2591 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38 27 45 5 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0373 ordered_query1854 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 27 38 5 5 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3042 ordered_query2551 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 38 27 5 42 2 14 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3053 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0366_0366 :
    rowColumnCheck integerGrams directData pair0366 366 = true :=
  row_decoded_column integerGrams directData pair0366 pair0366 366 pair_query0366.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0366 pair0366 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0366
    pair0366 5 46 5 46 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0366.permutations pair_query0366.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0366 pair0366 366 366 45 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0366 pair_query0366 holo_map045 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 46 46 0 0 5 46 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0381 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 46 5 46 45 4 0 0 6 1 1
    15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0381 ordered_query0381 mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 5 46 5 45 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3087 ordered_query3087 mixed_map045
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 5 5 0 0 46 5 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3128 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3087 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0366_1622 :
    rowColumnCheck integerGrams directData pair0366 1622 = true :=
  row_decoded_column integerGrams directData pair0366 pair1622 1622 pair_query1622.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0366 pair1622 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0366
    pair1622 5 46 31 41 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0366.permutations pair_query1622.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0366 pair1622 366 1622 45 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0366 pair_query1622 holo_map045
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 31 41 46 36 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0366 ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41
    31 46 9 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0376 ordered_query2123 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 31 41 5 9 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3113
    ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 41 31 5 36 2 14 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3123 ordered_query2082 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0366_1721 :
    rowColumnCheck integerGrams directData pair0366 1721 = true :=
  row_decoded_column integerGrams directData pair0366 pair1721 1721 pair_query1721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0366 pair1721 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0366
    pair1721 5 46 34 38 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0366.permutations pair_query1721.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0366 pair1721 366 1721 45 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0366 pair_query1721 holo_map045
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 38 46 40 2 2 5 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0369 ordered_query2592 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38
    34 46 5 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0373 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 38 5 5 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3116
    ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 38 34 5 40 2 14 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3120 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0403 (by decide +kernel) )) scalar036_00)

theorem coefficient_0367_0117 :
    rowColumnCheck integerGrams directData pair0367 117 = true :=
  row_decoded_column integerGrams directData pair0367 pair0117 117 pair_query0117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair0117 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0367
    pair0117 5 47 1 51 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0367.permutations pair_query0117.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0367 pair0117 367 117 29 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0367 pair_query0117 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 51 47 4 1 11 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0336 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 1 47 25 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0386 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 1 51 5 25 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3150 ordered_query3422 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 1 5 4 1 8 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0321 (by decide +kernel) )) scalar036_02)

theorem coefficient_0367_0306 :
    rowColumnCheck integerGrams directData pair0367 306 = true :=
  row_decoded_column integerGrams directData pair0367 pair0306 306 pair_query0306.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair0306 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0367
    pair0306 5 47 4 48 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0367.permutations pair_query0306.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0367 pair0306 367 306 29 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0367 pair_query0306 holo_map029
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 48 47 8 1 11 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0339 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 4 47 21 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0383 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 47 4 48 5 21 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3153 ordered_query3221 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 4 5 8 1 8 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0321 (by decide +kernel) )) scalar036_02)

theorem coefficient_0367_0367 :
    rowColumnCheck integerGrams directData pair0367 367 = true :=
  row_decoded_column integerGrams directData pair0367 pair0367 367 pair_query0367.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair0367 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0367 pair0367 5 47 5 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0367.permutations
    pair_query0367.permutations (row_hnum_of_cached_queries integerGrams directData pair0367 pair0367 367 367 29 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0367
    pair_query0367 holo_map029 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 47 47 0 0 5 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0340 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0382 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 47 5 47 29 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0382 ordered_query0382 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 5 47 5 29 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3154 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 5 5 0 0 47 5 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3154 (by decide +kernel) )) scalar036_03)

theorem coefficient_0367_0431 :
    rowColumnCheck integerGrams directData pair0367 431 = true :=
  row_decoded_column integerGrams directData pair0367 pair0431 431 pair_query0431.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair0431 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0367 pair0431 5 47 6 50 0 0 0 0 0 pair_query0367.permutations pair_query0431.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0367 pair0431 367 431 29 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0367 pair_query0431 holo_map029 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 50
    47 128 1 31 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 50 6 47 157 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0385 ordered_query0449 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 6 50 5 157 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3155 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 6 5 128 1 8 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3199 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0341 (by decide +kernel) )) scalar065_10)

theorem coefficient_0367_0490 :
    rowColumnCheck integerGrams directData pair0367 490 = true :=
  row_decoded_column integerGrams directData pair0367 pair0490 490 pair_query0490.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair0490 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0367 pair0490 5 47 7 49 0 0 0 0 0 pair_query0367.permutations pair_query0490.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0367 pair0490 367 490 29 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0367 pair_query0490 holo_map029 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 49
    47 136 1 21 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0858 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 49 7 47 149 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0384 ordered_query0516 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7 49 5 149 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3156 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 7 5 136 1 8 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0351 (by decide +kernel) )) scalar065_10)

theorem coefficient_0367_0611 :
    rowColumnCheck integerGrams directData pair0367 611 = true :=
  row_decoded_column integerGrams directData pair0367 pair0611 611 pair_query0611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair0611 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0367 pair0611 5 47 9 53 0 0 0 0 0 pair_query0367.permutations pair_query0611.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0367 pair0611 367 611 29 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0367 pair_query0611 holo_map029 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 9 53
    47 64 1 31 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 53 9 47 93 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0388 ordered_query0650 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9 53 5 93 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3158 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 9 5 64 1 8 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query0608 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0341 (by decide +kernel) )) scalar065_10)

theorem coefficient_0367_0832 :
    rowColumnCheck integerGrams directData pair0367 832 = true :=
  row_decoded_column integerGrams directData pair0367 pair0832 832 pair_query0832.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair0832 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0367 pair0832 5 47 13 52 0 0 0 0 0 pair_query0367.permutations pair_query0832.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0367 pair0832 367 832 29 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0367 pair_query0832 holo_map029 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 52
    47 68 1 21 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0858 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 52 13 47 89 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0387 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13 52 5 89 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 13 5 68 1 8 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0876 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0351 (by decide +kernel) )) scalar065_10)

theorem coefficient_0367_1866 :
    rowColumnCheck integerGrams directData pair0367 1866 = true :=
  row_decoded_column integerGrams directData pair0367 pair1866 1866 pair_query1866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair1866 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0367 pair1866 5 47 38 61 0 0 0 0 0 pair_query0367.permutations pair_query1866.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0367 pair1866 367 1866 29 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0367 pair_query1866 holo_map029 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 38
    61 47 5 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0373 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 61 38 47 24 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0396 ordered_query2593 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 38 61 5 24 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query4092 First066Data.first066_mixed_map024
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 61 38 5 5 2 20 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3210
    ordered_query2551 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0367_1944 :
    rowColumnCheck integerGrams directData pair0367 1944 = true :=
  row_decoded_column integerGrams directData pair0367 pair1944 1944 pair_query1944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0367 pair1944 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0367 pair1944 5 47 41 58 0 0 0 0 0 pair_query0367.permutations pair_query1944.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0367 pair1944 367 1944 29 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0367 pair_query1944 holo_map029 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41
    58 47 9 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0376 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 58 41 47 20 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0393 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 58 5 20 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query3891 First066Data.first066_mixed_map020
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 58 41 5 9 2 20 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3207
    ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0368_0051 :
    rowColumnCheck integerGrams directData pair0368 51 = true :=
  row_decoded_column integerGrams directData pair0368 pair0051 51 pair_query0051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0051 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0368 pair0051 5 48 0 51 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0368.permutations
    pair_query0051.permutations (row_hnum_of_cached_queries integerGrams directData pair0368 pair0051 368 51 21 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0368
    pair_query0051 holo_map021 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 51 48 12 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0335 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    51 0 48 25 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0386 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 51 5 25 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3216
    ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 0 5 12 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3267 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0368_0305 :
    rowColumnCheck integerGrams directData pair0368 305 = true :=
  row_decoded_column integerGrams directData pair0368 pair0305 305 pair_query0305.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0305 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0368 pair0305 5 48 4 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0368.permutations
    pair_query0305.permutations (row_hnum_of_cached_queries integerGrams directData pair0368 pair0305 368 305 21 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0368
    pair_query0305 holo_map021 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 47 48 8 1 11 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0339 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0448 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    47 4 48 29 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0382 ordered_query0316 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 4 47 5 29 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3220
    ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 4 5 8 1 18 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3263 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0721
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0368_0368 :
    rowColumnCheck integerGrams directData pair0368 368 = true :=
  row_decoded_column integerGrams directData pair0368 pair0368 368 pair_query0368.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0368 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0368
    pair0368 5 48 5 48 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0368.permutations pair_query0368.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0368 pair0368 368 368 21 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0368 holo_map021 holo_dim2
    holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 48 48 0 0 5 48 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0340
    ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 48 5 48 21 2 2 2 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0383 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0058
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 5 48 5 21 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3221 ordered_query3221 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 5 5 0 0 48 5 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3264 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3221 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0368_0430 :
    rowColumnCheck integerGrams directData pair0368 430 = true :=
  row_decoded_column integerGrams directData pair0368 pair0430 430 pair_query0430.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0430 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0368 pair0430 5 48 6 49 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0368.permutations
    pair_query0430.permutations (row_hnum_of_cached_queries integerGrams directData pair0368 pair0430 368 430 21 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0368
    pair_query0430 holo_map021 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 49 48 128 1 31 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0341 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 49 6 48 149 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0384 ordered_query0450 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 6 49 5 149 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3222 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 49 6 5 128 1 38 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3265 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1541 (by decide +kernel) )) scalar063_00)

theorem coefficient_0368_0491 :
    rowColumnCheck integerGrams directData pair0368 491 = true :=
  row_decoded_column integerGrams directData pair0368 pair0491 491 pair_query0491.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0491 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0368 pair0491 5 48 7 50 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0368.permutations
    pair_query0491.permutations (row_hnum_of_cached_queries integerGrams directData pair0368 pair0491 368 491 21 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0368
    pair_query0491 holo_map021 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7 50 48 136 1 21 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0342 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0878 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 50 7 48 157 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0385 ordered_query0517 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 7 50 5 157 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3223 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 50 7 5 136 1 28 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3266 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1151 (by decide +kernel) )) scalar063_00)

theorem coefficient_0368_0553 :
    rowColumnCheck integerGrams directData pair0368 553 = true :=
  row_decoded_column integerGrams directData pair0368 pair0553 553 pair_query0553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0553 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0368 pair0553 5 48 8 53 0 0 0 0 0 pair_query0368.permutations pair_query0553.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0368 pair0553 368 553 21 2 2 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0553 holo_map021 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 8 53
    48 72 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 53 8 48 93 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0388 ordered_query0584 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 8 53 5 93 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3224 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 8 5 72 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0541 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_0368_0778 :
    rowColumnCheck integerGrams directData pair0368 778 = true :=
  row_decoded_column integerGrams directData pair0368 pair0778 778 pair_query0778.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair0778 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0368 pair0778 5 48 12 52 0 0 0 0 0 pair_query0368.permutations pair_query0778.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0368 pair0778 368 778 21 2 2 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0368 pair_query0778 holo_map021 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 52
    48 76 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 52 12 48 89 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0387 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 12 52 5 89 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3228 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 12 5 76 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0809 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0368_1184 :
    rowColumnCheck integerGrams directData pair0368 1184 = true :=
  row_decoded_column integerGrams directData pair0368 pair1184 1184 pair_query1184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1184 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0368 pair1184 5 48 20 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0368.permutations
    pair_query1184.permutations (row_hnum_of_cached_queries integerGrams directData pair0368 pair1184 368 1184 21 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0368
    pair_query1184 holo_map021 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 54 48 10 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0355 ordered_query3666 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    54 20 48 31 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0389 ordered_query1388 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 20 54 5 31 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3236
    ordered_query3623 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 54 20 5 10 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3270 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0368_1486 :
    rowColumnCheck integerGrams directData pair0368 1486 = true :=
  row_decoded_column integerGrams directData pair0368 pair1486 1486 pair_query1486.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1486 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0368 pair1486 5 48 27 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0368.permutations
    pair_query1486.permutations (row_hnum_of_cached_queries integerGrams directData pair0368 pair1486 368 1486 21 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0368
    pair_query1486 holo_map021 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 55 48 42 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0362 ordered_query3733 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    55 27 48 63 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0390 ordered_query1857 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 27 55 5 63 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3243
    ordered_query3690 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 55 27 5 42 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3271 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0368_1739 :
    rowColumnCheck integerGrams directData pair0368 1739 = true :=
  row_decoded_column integerGrams directData pair0368 pair1739 1739 pair_query1739.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1739 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0368 pair1739 5 48 34 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0368.permutations
    pair_query1739.permutations (row_hnum_of_cached_queries integerGrams directData pair0368 pair1739 368 1739 21 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0368
    pair_query1739 holo_map021 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 56 48 40 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0369 ordered_query3800 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 56 34 48 61 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0391 ordered_query2326 mixed_map061 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 34 56 5 61 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3250 ordered_query3757 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    56 34 5 40 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3272 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0368_1837 :
    rowColumnCheck integerGrams directData pair0368 1837 = true :=
  row_decoded_column integerGrams directData pair0368 pair1837 1837 pair_query1837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1837 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0368 pair1837 5 48 37 61 0 0 0 0 0 pair_query0368.permutations pair_query1837.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0368 pair1837 368 1837 21 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1837 holo_map021 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    37 61 48 13 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0372 ordered_query4135 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 61 37 48 24 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0396 ordered_query2527 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 37 61 5 24 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3253 ordered_query4092
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 61 37 5 13 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3277 ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0368_1943 :
    rowColumnCheck integerGrams directData pair0368 1943 = true :=
  row_decoded_column integerGrams directData pair0368 pair1943 1943 pair_query1943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1943 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0368 pair1943 5 48 41 57 0 0 0 0 0 pair_query0368.permutations pair_query1943.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0368 pair1943 368 1943 21 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1943 holo_map021 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    41 57 48 9 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0376 ordered_query3867 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 57 41 48 28 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0392 ordered_query2795 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 41 57 5 28 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3257 ordered_query3824 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 57 41 5 9 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3273 ordered_query2752 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0368_1974 :
    rowColumnCheck integerGrams directData pair0368 1974 = true :=
  row_decoded_column integerGrams directData pair0368 pair1974 1974 pair_query1974.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1974 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0368
    pair1974 5 48 42 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0368.permutations pair_query1974.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0368 pair1974 368 1974 21 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0368 pair_query1974 holo_map021
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 42 63 48 73 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0377 ordered_query4269 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 63 42 48 92 3 5 17 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0398 ordered_query2862 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 42 63 5 92 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3258 ordered_query4226
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 63 42 5 73 3 14 12 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3279 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_01)

theorem coefficient_0368_1997 :
    rowColumnCheck integerGrams directData pair0368 1997 = true :=
  row_decoded_column integerGrams directData pair0368 pair1997 1997 pair_query1997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0368 pair1997 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0368 pair1997 5 48 43 62 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0368.permutations
    pair_query1997.permutations (row_hnum_of_cached_queries integerGrams directData pair0368 pair1997 368 1997 21 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0368
    pair_query1997 holo_map021 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 43 62 48 77 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0378 ordered_query4202 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    62 43 48 88 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0397 ordered_query2929 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 43 62 5 88 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3259 ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    62 43 5 77 3 14 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3278 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0369_0246 :
    rowColumnCheck integerGrams directData pair0369 246 = true :=
  row_decoded_column integerGrams directData pair0369 pair0246 246 pair_query0246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0369 pair0246 5 49 3 51 0 0 0 0 0 pair_query0369.permutations pair_query0246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0369 pair0246 369 246 149 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0246 holo_map149 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3
    51 49 140 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0338 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 51 3 49 25 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0386 ordered_query0250 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 3 51 5 25 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3286 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 3 5 140 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_0369_0308 :
    rowColumnCheck integerGrams directData pair0369 308 = true :=
  row_decoded_column integerGrams directData pair0369 pair0308 308 pair_query0308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0308 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0369 pair0308 5 49 4 50 0 0 0 0 0 pair_query0369.permutations pair_query0308.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0369 pair0308 369 308 149 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0308 holo_map149 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    50 49 8 1 11 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0478 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 50 4 49 157 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0385 ordered_query0317 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0055
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 4 50 5 157 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3287 ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 4 5 8 1 28 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0369_0369 :
    rowColumnCheck integerGrams directData pair0369 369 = true :=
  row_decoded_column integerGrams directData pair0369 pair0369 369 pair_query0369.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0369 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0369
    pair0369 5 49 5 49 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0369.permutations pair_query0369.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0369 pair0369 369 369 149 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0369 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 49 49 0 0 5 49 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0384 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 49 5
    49 149 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0384 ordered_query0384 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 5 49 5 149 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3288
    ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 5 5 0 0 49 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3332 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3288 (by decide +kernel) )) scalar056_13)

theorem coefficient_0369_0429 :
    rowColumnCheck integerGrams directData pair0369 429 = true :=
  row_decoded_column integerGrams directData pair0369 pair0429 429 pair_query0429.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0429 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0369
    pair0429 5 49 6 48 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0369.permutations pair_query0429.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0369 pair0429 369 429 149 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0429
    holo_map149 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6 48 49 128 1 31 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0341 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    48 6 49 21 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0383 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 48 5 21 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3289
    ordered_query3221 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 6 5 128 1 28 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1141
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0369_0488 :
    rowColumnCheck integerGrams directData pair0369 488 = true :=
  row_decoded_column integerGrams directData pair0369 pair0488 488 pair_query0488.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0488 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0369 pair0488 5 49 7 47 0 0 0 0 0 pair_query0369.permutations pair_query0488.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0369 pair0488 369 488 149 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0488 holo_map149 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 7
    47 49 136 1 21 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0342 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0848 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 47 7 49 29 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query0518 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 7 47 5 29 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3290 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 7 5 136 1 18 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3330 ordered_query0474 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0751 (by decide +kernel) )) scalar065_10)

theorem coefficient_0369_0724 :
    rowColumnCheck integerGrams directData pair0369 724 = true :=
  row_decoded_column integerGrams directData pair0369 pair0724 724 pair_query0724.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0724 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0369
    pair0724 5 49 11 53 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0369.permutations pair_query0724.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0369 pair0724 369 724 149 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0369 pair_query0724 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 53 49 200 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0346 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 53 11 49 93 3 5 4 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0388 ordered_query0786 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0094
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 11 53 5 93 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3294 ordered_query3556
    mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 11 5 200 2 6 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191 (by decide +kernel) )) scalar056_06)

theorem coefficient_0369_0937 :
    rowColumnCheck integerGrams directData pair0369 937 = true :=
  row_decoded_column integerGrams directData pair0369 pair0937 937 pair_query0937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair0937 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0369 pair0937 5 49 15 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0369.permutations
    pair_query0937.permutations (row_hnum_of_cached_queries integerGrams directData pair0369 pair0937 369 937 149 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0369
    pair_query0937 holo_map149 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 52 49 204 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0350 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    52 15 49 89 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0387 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 15 52 5 89 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3298
    ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 15 5 204 2 6 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3335 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0369_1921 :
    rowColumnCheck integerGrams directData pair0369 1921 = true :=
  row_decoded_column integerGrams directData pair0369 pair1921 1921 pair_query1921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair1921 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0369
    pair1921 5 49 40 61 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0369.permutations pair_query1921.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0369 pair1921 369 1921 149 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0369 pair_query1921
    holo_map149 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 40 61 49 141 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0375 ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    61 40 49 24 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0396 ordered_query2729 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 40 61 5 24 2 22 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3323 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 61 40 5 141 3 14 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3344 ordered_query2685 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_05)

theorem coefficient_0369_1946 :
    rowColumnCheck integerGrams directData pair0369 1946 = true :=
  row_decoded_column integerGrams directData pair0369 pair1946 1946 pair_query1946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0369 pair1946 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0369 pair1946 5 49 41 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0369.permutations
    pair_query1946.permutations (row_hnum_of_cached_queries integerGrams directData pair0369 pair1946 369 1946 149 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0369
    pair_query1946 holo_map149 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 60 49 9 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0376 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5
    60 41 49 156 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0395 ordered_query2796 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 41 60 5 156 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3324 ordered_query4025 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    60 41 5 9 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3343 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0627 (by decide +kernel) )) scalar056_02)

theorem coefficient_0370_0182 :
    rowColumnCheck integerGrams directData pair0370 182 = true :=
  row_decoded_column integerGrams directData pair0370 pair0182 182 pair_query0182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair0182 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0370 pair0182 5 50 2 51 0 0 0 0 0 pair_query0370.permutations pair_query0182.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0370 pair0182 370 182 157 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0370 pair_query0182 holo_map157 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2
    51 50 132 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0337 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 51 2 50 25 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0386 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 51 5 25 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 2 5 132 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0370_0307 :
    rowColumnCheck integerGrams directData pair0370 307 = true :=
  row_decoded_column integerGrams directData pair0370 pair0307 307 pair_query0307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair0307 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0370 pair0307 5 50 4 49 0 0 0 0 0 pair_query0370.permutations pair_query0307.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0370 pair0307 370 307 157 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0370 pair_query0307 holo_map157 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4
    49 50 8 1 11 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0339 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0468 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 5 49 4 50 149 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0384 ordered_query0318 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 4 49 5 149 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3354 ordered_query3288 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 4 5 8 1 38 1 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399 ordered_query0273 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1521 (by decide +kernel) )) scalar065_10)

theorem coefficient_0370_0370 :
    rowColumnCheck integerGrams directData pair0370 370 = true :=
  row_decoded_column integerGrams directData pair0370 pair0370 370 pair_query0370.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair0370 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0370
    pair0370 5 50 5 50 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0370.permutations pair_query0370.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0370 pair0370 370 370 157 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0370 pair_query0370 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 50 50 0 0 5 50 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0340 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0385 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 50 5
    50 157 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0385 ordered_query0385 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 5 50 5 157 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3355
    ordered_query3355 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 5 5 0 0 50 5 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3400 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3355 (by decide +kernel) )) scalar056_13)

theorem coefficient_0370_0428 :
    rowColumnCheck integerGrams directData pair0370 428 = true :=
  row_decoded_column integerGrams directData pair0370 pair0428 428 pair_query0428.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0370 pair0428 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0370 pair0428 5 50 6 47 0 0 0 0 0 pair_query0370.permutations pair_query0428.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0370 pair0428 370 428 157 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0370 pair_query0428 holo_map157 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 6
    47 50 128 1 31 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0341 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 47 6 50 29 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0382 ordered_query0452 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 6 47 5 29 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3356 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 6 5 128 1 18 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0407 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0741 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
