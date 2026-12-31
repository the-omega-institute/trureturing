/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch007.coefficient_0230_1202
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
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

theorem coefficient_0230_1202 :
    rowColumnCheck integerGrams directData pair0230 1202 = true :=
  row_decoded_column integerGrams directData pair0230 pair1202 1202 pair_query1202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0230 pair1202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0230 pair1202 3 35 21 26 0 0 0 0 0 pair_query0230.permutations pair_query1202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0230 pair1202 230 1202 228 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0230 pair_query1202 holo_map228 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    21 26 35 198 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 21 35 34 1 3 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 26 3 34 1 35 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2366 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 26 21 3 198 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2371 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0231_0231 :
    rowColumnCheck integerGrams directData pair0231 231 = true :=
  row_decoded_column integerGrams directData pair0231 pair0231 231 pair_query0231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0231 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0231 pair0231 3 36 3 36 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0231.permutations
    pair_query0231.permutations (row_hnum_of_cached_queries integerGrams directData pair0231 pair0231 231 231 224 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0231
    pair_query0231 holo_map224 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 36 36 0 0 3 36 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0237 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 36 3 36 224 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0237 ordered_query0237 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 3 36 3 224 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2415 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36
    36 3 3 0 0 36 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2448 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2415 (by decide +kernel) )) scalar030_06)

theorem coefficient_0231_0476 :
    rowColumnCheck integerGrams directData pair0231 476 = true :=
  row_decoded_column integerGrams directData pair0231 pair0476 476 pair_query0476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0476 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0231 pair0476 3 36 7 35 0 0 0 0 0 pair_query0231.permutations pair_query0476.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0231 pair0476 231 476 224 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0476 holo_map224 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    35 36 4 1 3 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 35 7 36 228 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query0505 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 7 35 3 228 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2419 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 7 3 4 1 36 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2447 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) )) scalar065_10)

theorem coefficient_0231_0705 :
    rowColumnCheck integerGrams directData pair0231 705 = true :=
  row_decoded_column integerGrams directData pair0231 pair0705 705 pair_query0705.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0705 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0231 pair0705 3 36 11 34 0 0 0 0 0 pair_query0231.permutations pair_query0705.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0231 pair0705 231 705 224 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0705 holo_map224 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11
    34 36 68 1 3 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 11 36 164 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query0773 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 11 34 3 164 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2423 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 11 3 68 1 36 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2446 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) )) scalar065_10)

theorem coefficient_0231_0759 :
    rowColumnCheck integerGrams directData pair0231 759 = true :=
  row_decoded_column integerGrams directData pair0231 pair0759 759 pair_query0759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0759 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0231
    pair0759 3 36 12 33 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0231.permutations pair_query0759.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0231 pair0759 231 759 224 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0759 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 33 36 192 2 1 4 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 12 36 32 1 3 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0234 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 33 3 32 1 16 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2424
    ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 12 3 192 2 13 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2445 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0231_0812 :
    rowColumnCheck integerGrams directData pair0231 812 = true :=
  row_decoded_column integerGrams directData pair0231 pair0812 812 pair_query0812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0812 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0231 pair0812 3 36 13 32 0 0 0 0 0 pair_query0231.permutations pair_query0812.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0231 pair0812 231 812 224 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0812 holo_map224 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13
    32 36 200 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 13 36 40 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query0907 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 13 32 3 40 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2425 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 13 3 200 2 13 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2444 ordered_query0874 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_0231_0864 :
    rowColumnCheck integerGrams directData pair0231 864 = true :=
  row_decoded_column integerGrams directData pair0231 pair0864 864 pair_query0864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0864 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0231 pair0864 3 36 14 31 0 0 0 0 0 pair_query0231.permutations pair_query0864.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0231 pair0864 231 864 224 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0864 holo_map224 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 14
    31 36 72 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 31 14 36 168 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query0974 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 14 31 3 168 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2426 ordered_query2080 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 14 3 72 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2443
    ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) )) scalar065_10)

theorem coefficient_0231_0915 :
    rowColumnCheck integerGrams directData pair0231 915 = true :=
  row_decoded_column integerGrams directData pair0231 pair0915 915 pair_query0915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair0915 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0231
    pair0915 3 36 15 30 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0231.permutations pair_query0915.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0231 pair0915 231 915 224 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0231 pair_query0915 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 30 36 64 1 3 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0216 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 15 36 160 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0231 ordered_query1041 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 15 30 3 160 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2427
    ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 15 3 64 1 16 13 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2442 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0231_1112 :
    rowColumnCheck integerGrams directData pair0231 1112 = true :=
  row_decoded_column integerGrams directData pair0231 pair1112 1112 pair_query1112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair1112 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0231 pair1112 3 36 19 29 0 0 0 0 0 pair_query0231.permutations pair_query1112.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0231 pair1112 231 1112 224 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0231 pair_query1112 holo_map224 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 29 36 2 1 3 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 29 19 36 226 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query1309 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 19 29 3 226 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2431 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 19 3 2 1 36 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2441 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) )) scalar065_10)

theorem coefficient_0231_1247 :
    rowColumnCheck integerGrams directData pair0231 1247 = true :=
  row_decoded_column integerGrams directData pair0231 pair1247 1247 pair_query1247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0231 pair1247 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0231 pair1247 3 36 22 26 0 0 0 0 0 pair_query0231.permutations pair_query1247.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0231 pair1247 231 1247 224 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0231 pair_query1247 holo_map224 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    22 26 36 194 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 22 36 34 1 3 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query1510 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 26 3 34 1 36 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2434 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1453 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 22 3 194 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2438 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0232_0040 :
    rowColumnCheck integerGrams directData pair0232 40 = true :=
  row_decoded_column integerGrams directData pair0232 pair0040 40 pair_query0040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0040 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0232 pair0040 3 37 0 40 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0232.permutations
    pair_query0040.permutations (row_hnum_of_cached_queries integerGrams directData pair0232 pair0040 232 40 129 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0232
    pair_query0040 holo_map129 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 40 37 128 1 10 17 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 0 37 1 1 3 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0241 ordered_query0037 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 40 3 1 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 40 0 3 128 1 7 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2519 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0280 (by decide +kernel) )) scalar030_05)

theorem coefficient_0232_0105 :
    rowColumnCheck integerGrams directData pair0232 105 = true :=
  row_decoded_column integerGrams directData pair0232 pair0105 105 pair_query0105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0105 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0232 pair0105 3 37 1 39 0 0 0 0 0 pair_query0232.permutations pair_query0105.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0232 pair0105 232 105 129 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0232 pair_query0105 holo_map129 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1
    39 37 136 1 30 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1217 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 39 1 37 9 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 1 39 3 9 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2480 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 1 3 136 1 7 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0300 (by decide +kernel) )) scalar065_10)

theorem coefficient_0232_0169 :
    rowColumnCheck integerGrams directData pair0232 169 = true :=
  row_decoded_column integerGrams directData pair0232 pair0169 169 pair_query0169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0169 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0232 pair0169 3 37 2 38 0 0 0 0 0 pair_query0232.permutations pair_query0169.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0232 pair0169 232 169 129 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0232 pair_query0169 holo_map129 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    38 37 8 1 30 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1217 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 38 2 37 137 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 2 38 3 137 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2481 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 2 3 8 1 7 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0300 (by decide +kernel) )) scalar065_10)

theorem coefficient_0232_0232 :
    rowColumnCheck integerGrams directData pair0232 232 = true :=
  row_decoded_column integerGrams directData pair0232 pair0232 232 pair_query0232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0232 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0232
    pair0232 3 37 3 37 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0232.permutations pair_query0232.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0232 pair0232 232 232 129 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0232 pair_query0232 holo_map129 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 37 37 0 0 3 37 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0204
    ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 3 37 129 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0238 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 3 37 3 129 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2482 ordered_query2482
    mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 3 3 0 0 37 3 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2516 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2482 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0232_0482 :
    rowColumnCheck integerGrams directData pair0232 482 = true :=
  row_decoded_column integerGrams directData pair0232 pair0482 482 pair_query0482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0482 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0232 pair0482 3 37 7 41 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0232.permutations
    pair_query0482.permutations (row_hnum_of_cached_queries integerGrams directData pair0232 pair0482 232 482 129 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0232
    pair_query0482 holo_map129 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 41 37 4 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0208 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    41 7 37 133 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0242 ordered_query0506 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 7 41 3 133 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2486
    ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 7 3 4 1 7 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0293
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0232_0713 :
    rowColumnCheck integerGrams directData pair0232 713 = true :=
  row_decoded_column integerGrams directData pair0232 pair0713 713 pair_query0713.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0713 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0232 pair0713 3 37 11 42 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0232.permutations
    pair_query0713.permutations (row_hnum_of_cached_queries integerGrams directData pair0232 pair0713 232 713 129 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0232
    pair_query0713 holo_map129 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 42 37 68 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0212 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    42 11 37 197 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0243 ordered_query0774 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 11 42 3 197 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2490
    ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 11 3 68 1 7 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0293
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0232_0928 :
    rowColumnCheck integerGrams directData pair0232 928 = true :=
  row_decoded_column integerGrams directData pair0232 pair0928 928 pair_query0928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair0928 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0232 pair0928 3 37 15 43 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0232.permutations
    pair_query0928.permutations (row_hnum_of_cached_queries integerGrams directData pair0232 pair0928 232 928 129 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0232
    pair_query0928 holo_map129 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 43 37 64 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0216 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    43 15 37 193 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0244 ordered_query1042 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 15 43 3 193 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2494
    ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 15 3 64 1 7 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2522 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0293
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0232_1127 :
    rowColumnCheck integerGrams directData pair0232 1127 = true :=
  row_decoded_column integerGrams directData pair0232 pair1127 1127 pair_query1127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair1127 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0232 pair1127 3 37 19 44 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0232.permutations
    pair_query1127.permutations (row_hnum_of_cached_queries integerGrams directData pair0232 pair1127 232 1127 129 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0232
    pair_query1127 holo_map129 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 44 37 2 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0220 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 44 19 37 131 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0245 ordered_query1310 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 19 44 3 131 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2498 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    44 19 3 2 1 7 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2523 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0293 (by decide +kernel) )) scalar063_03)

theorem coefficient_0232_1436 :
    rowColumnCheck integerGrams directData pair0232 1436 = true :=
  row_decoded_column integerGrams directData pair0232 pair1436 1436 pair_query1436.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair1436 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0232 pair1436 3 37 26 45 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0232.permutations
    pair_query1436.permutations (row_hnum_of_cached_queries integerGrams directData pair0232 pair1436 232 1436 129 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0232
    pair_query1436 holo_map129 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 45 37 34 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0227 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 45 26 37 163 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0246 ordered_query1779 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 26 45 3 163 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2505 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    45 26 3 34 1 7 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2524 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0293 (by decide +kernel) )) scalar063_03)

theorem coefficient_0232_1696 :
    rowColumnCheck integerGrams directData pair0232 1696 = true :=
  row_decoded_column integerGrams directData pair0232 pair1696 1696 pair_query1696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair1696 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0232 pair1696 3 37 33 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0232.permutations
    pair_query1696.permutations (row_hnum_of_cached_queries integerGrams directData pair0232 pair1696 232 1696 129 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0232
    pair_query1696 holo_map129 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 46 37 32 1 3 17 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0234 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0137 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 46 33 37 161 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0247 ordered_query2248 First066Data.first066_mixed_map161
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 33 46 3 161 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2512 ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 46 33 3 32 1 7 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2525 ordered_query2214 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0293 (by decide +kernel) )) scalar063_03)

theorem coefficient_0232_2081 :
    rowColumnCheck integerGrams directData pair0232 2081 = true :=
  row_decoded_column integerGrams directData pair0232 pair2081 2081 pair_query2081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair2081 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0232 pair2081 3 37 47 60 0 0 0 0 0 pair_query0232.permutations pair_query2081.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0232 pair2081 232 2081 129 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0232 pair_query2081 holo_map129 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47
    60 37 145 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0248 ordered_query4057 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 47 37 16 1 3 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 60 3 16 1 30 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2526 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 60 47 3 145 2 20 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2539 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0232_2099 :
    rowColumnCheck integerGrams directData pair0232 2099 = true :=
  row_decoded_column integerGrams directData pair0232 pair2099 2099 pair_query2099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair2099 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0232 pair2099 3 37 48 59 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0232.permutations
    pair_query2099.permutations (row_hnum_of_cached_queries integerGrams directData pair0232 pair2099 232 2099 129 2 1 13 14 1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0232
    pair_query2099 holo_map129 holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48 59 37 153 2 9 25 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0249 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 48 37 24 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0260 ordered_query3253
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 48 59 3 24 2 24 18 28 (-1) 1
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2527 ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 59 48 3 153 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
    ordered_query2538 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0232_2116 :
    rowColumnCheck integerGrams directData pair0232 2116 = true :=
  row_decoded_column integerGrams directData pair0232 pair2116 2116 pair_query2116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair2116 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0232
    pair2116 3 37 49 58 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0232.permutations pair_query2116.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0232 pair2116 232 2116 129 2 1 12 14 1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0232 pair_query2116 holo_map129
    holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 49 58 37 25 2 9 25 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0250 ordered_query3923 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58 49 37 152 2 9 21 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0259 ordered_query3320 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 49 58 3 152 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2528
    ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 58 49 3 25 2 20 18 28
    (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2537 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0232_2132 :
    rowColumnCheck integerGrams directData pair0232 2132 = true :=
  row_decoded_column integerGrams directData pair0232 pair2132 2132 pair_query2132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0232 pair2132 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0232 pair2132 3 37 50 57 0 0 0 0 0 pair_query0232.permutations pair_query2132.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0232 pair2132 232 2132 129 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0232 pair_query2132 holo_map129 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    57 37 17 1 3 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 57 50 37 144 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0258 ordered_query3387 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 50 57 3 144 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2529 ordered_query3822
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 50 3 17 1 20 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2536 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0813 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_0039 :
    rowColumnCheck integerGrams directData pair0233 39 = true :=
  row_decoded_column integerGrams directData pair0233 pair0039 39 pair_query0039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair0039 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair0039 3 38 0 39 0 0 0 0 0 pair_query0233.permutations pair_query0039.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair0039 233 39 137 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query0039 holo_map137 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0
    39 38 128 1 10 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0427 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 39 0 38 9 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query0038 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 0 39 3 9 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2546 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 0 3 128 1 37 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2585 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1480 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_0106 :
    rowColumnCheck integerGrams directData pair0233 106 = true :=
  row_decoded_column integerGrams directData pair0233 pair0106 106 pair_query0106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair0106 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0233 pair0106 3 38 1 40 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0233.permutations
    pair_query0106.permutations (row_hnum_of_cached_queries integerGrams directData pair0233 pair0106 233 106 137 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0233 pair_query0106 holo_map137 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 40 38 136 1 30 37 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0202 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 40 1 38 1 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0241 ordered_query0105 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 1 40 3 1 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2547 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 38 40 1 3 136 1 27 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2586 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1100 (by decide +kernel) )) scalar030_02)

theorem coefficient_0233_0168 :
    rowColumnCheck integerGrams directData pair0233 168 = true :=
  row_decoded_column integerGrams directData pair0233 pair0168 168 pair_query0168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair0168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair0168 3 38 2 37 0 0 0 0 0 pair_query0233.permutations pair_query0168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair0168 233 168 137 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query0168 holo_map137 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    37 38 8 1 30 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1207 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 37 2 38 129 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0238 ordered_query0172 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 2 37 3 129 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2548 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 2 3 8 1 17 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2583 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_0233 :
    rowColumnCheck integerGrams directData pair0233 233 = true :=
  row_decoded_column integerGrams directData pair0233 pair0233 233 pair_query0233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair0233 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0233 pair0233 3 38 3 38 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0233.permutations
    pair_query0233.permutations (row_hnum_of_cached_queries integerGrams directData pair0233 pair0233 233 233 137 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0233
    pair_query0233 holo_map137 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 38 38 0 0 3 38 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0239 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 38 3 38 137 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0239 ordered_query0239 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 3 38 3 137 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2549 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    38 3 3 0 0 38 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2584 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2549 (by decide +kernel) )) scalar047_03)

theorem coefficient_0233_0422 :
    rowColumnCheck integerGrams directData pair0233 422 = true :=
  row_decoded_column integerGrams directData pair0233 pair0422 422 pair_query0422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair0422 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair0422 3 38 6 41 0 0 0 0 0 pair_query0233.permutations pair_query0422.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair0422 233 422 137 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query0422 holo_map137 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    41 38 12 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 41 6 38 133 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query0440 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0003
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 6 41 3 133 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2552 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 6 3 12 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_0657 :
    rowColumnCheck integerGrams directData pair0233 657 = true :=
  row_decoded_column integerGrams directData pair0233 pair0657 657 pair_query0657.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair0657 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair0657 3 38 10 42 0 0 0 0 0 pair_query0233.permutations pair_query0657.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair0657 233 657 137 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query0657 holo_map137 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 42 38 76 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 42 10 38 197 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query0708 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 10 42 3 197 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2556 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 10 3 76 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_0876 :
    rowColumnCheck integerGrams directData pair0233 876 = true :=
  row_decoded_column integerGrams directData pair0233 pair0876 876 pair_query0876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair0876 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair0876 3 38 14 43 0 0 0 0 0 pair_query0233.permutations pair_query0876.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair0876 233 876 137 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query0876 holo_map137 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    14 43 38 72 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 43 14 38 193 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query0976 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 14 43 3 193 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2560 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 14 3 72 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_1079 :
    rowColumnCheck integerGrams directData pair0233 1079 = true :=
  row_decoded_column integerGrams directData pair0233 pair1079 1079 pair_query1079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair1079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair1079 3 38 18 44 0 0 0 0 0 pair_query0233.permutations pair_query1079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair1079 233 1079 137 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query1079 holo_map137 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 44 38 10 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 44 18 38 131 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query1244 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 18 44 3 131 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2564 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 18 3 10 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2590 ordered_query1209 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_1395 :
    rowColumnCheck integerGrams directData pair0233 1395 = true :=
  row_decoded_column integerGrams directData pair0233 pair1395 1395 pair_query1395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair1395 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair1395 3 38 25 45 0 0 0 0 0 pair_query0233.permutations pair_query1395.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair1395 233 1395 137 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query1395 holo_map137 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 45 38 42 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query3053 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 45 25 38 163 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query1713 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 25 45 3 163 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2571 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 45 25 3 42 2 5 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2591 ordered_query1678 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_1662 :
    rowColumnCheck integerGrams directData pair0233 1662 = true :=
  row_decoded_column integerGrams directData pair0233 pair1662 1662 pair_query1662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair1662 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair1662 3 38 32 46 0 0 0 0 0 pair_query0233.permutations pair_query1662.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair1662 233 1662 137 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query1662 holo_map137 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 46 38 40 2 9 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query3120 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 46 32 38 161 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query2182 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 32 46 3 161 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2578 ordered_query3085
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 46 32 3 40 2 5 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2592 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_2080 :
    rowColumnCheck integerGrams directData pair0233 2080 = true :=
  row_decoded_column integerGrams directData pair0233 pair2080 2080 pair_query2080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair2080 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233
    pair2080 3 38 47 59 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0233.permutations pair_query2080.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0233 pair2080 233 2080 137 2 9 10 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0233 pair_query2080 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 59 38 145 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0248 ordered_query3991 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 59 47 38 24 2 9 20 28 1
    (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0260 ordered_query3187 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 47 59 3 24 2 25 18 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2593
    ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 59 47 3 145 2 23 10
    28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2605 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0233_2100 :
    rowColumnCheck integerGrams directData pair0233 2100 = true :=
  row_decoded_column integerGrams directData pair0233 pair2100 2100 pair_query2100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair2100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair2100 3 38 48 60 0 0 0 0 0 pair_query0233.permutations pair_query2100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair2100 233 2100 137 2 9 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query2100 holo_map137 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 3 48 60 38 153 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query4058 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 48 38 16 1 3 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3254 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 48 60 3 16 1 31 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2594 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 60 48 3 153 2 22 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2606 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0233_2115 :
    rowColumnCheck integerGrams directData pair0233 2115 = true :=
  row_decoded_column integerGrams directData pair0233 pair2115 2115 pair_query2115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair2115 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0233 pair2115 3 38 49 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0233.permutations
    pair_query2115.permutations (row_hnum_of_cached_queries integerGrams directData pair0233 pair2115 233 2115 137 2 9 11 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0233
    pair_query2115 holo_map137 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 49 57 38 25 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0250 ordered_query3857 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    57 49 38 144 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0258 ordered_query3321 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 49 57 3 144 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query2595 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 38 57 49 3 25 2 21 18 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2603 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0233_2133 :
    rowColumnCheck integerGrams directData pair0233 2133 = true :=
  row_decoded_column integerGrams directData pair0233 pair2133 2133 pair_query2133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0233 pair2133 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0233 pair2133 3 38 50 58 0 0 0 0 0 pair_query0233.permutations pair_query2133.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0233 pair2133 233 2133 137 2 9 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0233 pair_query2133 holo_map137 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 3 50 58 38 17 1 3 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query3924 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58 50 38 152 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query3388 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 50 58 3 152 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2596 ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 58
    50 3 17 1 21 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2604 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_0234_0038 :
    rowColumnCheck integerGrams directData pair0234 38 = true :=
  row_decoded_column integerGrams directData pair0234 pair0038 38 pair_query0038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair0038 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair0038 3 39 0 38 0 0 0 0 0 pair_query0234.permutations pair_query0038.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair0038 234 38 9 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query0038 holo_map009 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 38 39
    128 1 10 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0437 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 38 0 39 137 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query0039 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 0 38 3 137 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2613 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 38 0 3 128 1 27 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2651 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_0103 :
    rowColumnCheck integerGrams directData pair0234 103 = true :=
  row_decoded_column integerGrams directData pair0234 pair0103 103 pair_query0103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair0103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair0103 3 39 1 37 0 0 0 0 0 pair_query0234.permutations pair_query0103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair0103 234 103 9 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query0103 holo_map009 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 37
    39 136 1 30 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1207 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 37 1 39 129 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0238 ordered_query0106 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 1 37 3 129 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2614 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 1 3 136 1 17 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2650 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_0171 :
    rowColumnCheck integerGrams directData pair0234 171 = true :=
  row_decoded_column integerGrams directData pair0234 pair0171 171 pair_query0171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair0171 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0234 pair0171 3 39 2 40 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0234.permutations
    pair_query0171.permutations (row_hnum_of_cached_queries integerGrams directData pair0234 pair0171 234 171 9 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0234
    pair_query0171 holo_map009 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 40 39 8 1 30 37 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 2 39 1 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0241 ordered_query0173 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 2 40 3 1 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query2615 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 39 40 2 3 8 1 27 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2653 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1100 (by decide +kernel) )) scalar030_02)

theorem coefficient_0234_0234 :
    rowColumnCheck integerGrams directData pair0234 234 = true :=
  row_decoded_column integerGrams directData pair0234 pair0234 234 pair_query0234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair0234 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0234 pair0234 3 39 3 39 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0234.permutations
    pair_query0234.permutations (row_hnum_of_cached_queries integerGrams directData pair0234 pair0234 234 234 9 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0234
    pair_query0234 holo_map009 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 39 39 0 0 3 39 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0240 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 39 3 39 9 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0240 ordered_query0240 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 3 39 3 9 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2616 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    39 3 3 0 0 39 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2652 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2616 (by decide +kernel) )) scalar047_03)

theorem coefficient_0234_0361 :
    rowColumnCheck integerGrams directData pair0234 361 = true :=
  row_decoded_column integerGrams directData pair0234 pair0361 361 pair_query0361.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair0361 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair0361 3 39 5 41 0 0 0 0 0 pair_query0234.permutations pair_query0361.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair0361 234 361 9 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query0361 holo_map009 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 41
    39 140 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 41 5 39 133 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query0374 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 5 41 3 133 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2618 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 5 3 140 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_0600 :
    rowColumnCheck integerGrams directData pair0234 600 = true :=
  row_decoded_column integerGrams directData pair0234 pair0600 600 pair_query0600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair0600 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair0600 3 39 9 42 0 0 0 0 0 pair_query0234.permutations pair_query0600.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair0600 234 600 9 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query0600 holo_map009 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 42
    39 204 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 42 9 39 197 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query0642 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 9 42 3 197 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2622 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 9 3 204 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_0823 :
    rowColumnCheck integerGrams directData pair0234 823 = true :=
  row_decoded_column integerGrams directData pair0234 pair0823 823 pair_query0823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair0823 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair0823 3 39 13 43 0 0 0 0 0 pair_query0234.permutations pair_query0823.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair0823 234 823 9 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query0823 holo_map009 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13 43
    39 200 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 43 13 39 193 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query0910 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 13 43 3 193 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2626 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 13 3 200 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0874 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_1030 :
    rowColumnCheck integerGrams directData pair0234 1030 = true :=
  row_decoded_column integerGrams directData pair0234 pair1030 1030 pair_query1030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair1030 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair1030 3 39 17 44 0 0 0 0 0 pair_query0234.permutations pair_query1030.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair1030 234 1030 9 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query1030 holo_map009 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17 44
    39 138 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 44 17 39 131 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query1178 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 17 44 3 131 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2630 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 17 3 138 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2657 ordered_query1142 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_1353 :
    rowColumnCheck integerGrams directData pair0234 1353 = true :=
  row_decoded_column integerGrams directData pair0234 pair1353 1353 pair_query1353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair1353 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair1353 3 39 24 45 0 0 0 0 0 pair_query0234.permutations pair_query1353.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair1353 234 1353 9 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query1353 holo_map009 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24 45
    39 170 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 45 24 39 163 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query1647 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 24 45 3 163 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2637 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 24 3 170 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2658 ordered_query1611 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_1627 :
    rowColumnCheck integerGrams directData pair0234 1627 = true :=
  row_decoded_column integerGrams directData pair0234 pair1627 1627 pair_query1627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair1627 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair1627 3 39 31 46 0 0 0 0 0 pair_query0234.permutations pair_query1627.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair1627 234 1627 9 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query1627 holo_map009 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31 46
    39 168 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 46 31 39 161 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query2116 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 31 46 3 161 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2644 ordered_query3085
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 46 31 3 168 2 5 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2659 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_2079 :
    rowColumnCheck integerGrams directData pair0234 2079 = true :=
  row_decoded_column integerGrams directData pair0234 pair2079 2079 pair_query2079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair2079 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0234 pair2079 3 39 47 58 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0234.permutations
    pair_query2079.permutations (row_hnum_of_cached_queries integerGrams directData pair0234 pair2079 234 2079 9 2 9 10 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0234
    pair_query2079 holo_map009 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 58 39 145 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0248 ordered_query3925 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    58 47 39 152 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0259 ordered_query3188 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 47 58 3 152 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2660 ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 39 58 47 3 145 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2671 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0234_2097 :
    rowColumnCheck integerGrams directData pair0234 2097 = true :=
  row_decoded_column integerGrams directData pair0234 pair2097 2097 pair_query2097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair2097 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234
    pair2097 3 39 48 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0234.permutations pair_query2097.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0234 pair2097 234 2097 9 2 9 11 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0234 pair_query2097 holo_map009
    holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48 57 39 153 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0249 ordered_query3858 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 48 39 144 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0258 ordered_query3255 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 48 57 3 144 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2661
    ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 57 48 3 153 2 21 18
    28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2670 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0234_2118 :
    rowColumnCheck integerGrams directData pair0234 2118 = true :=
  row_decoded_column integerGrams directData pair0234 pair2118 2118 pair_query2118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair2118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair2118 3 39 49 60 0 0 0 0 0 pair_query0234.permutations pair_query2118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair2118 234 2118 9 2 9 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query2118 holo_map009 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 49
    60 39 25 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query4059 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 49 39 16 1 3 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3322 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 49 60 3 16 1 32 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2662 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 60 49 3 25 2 22 18 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2673 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0234_2134 :
    rowColumnCheck integerGrams directData pair0234 2134 = true :=
  row_decoded_column integerGrams directData pair0234 pair2134 2134 pair_query2134.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0234 pair2134 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0234 pair2134 3 39 50 59 0 0 0 0 0 pair_query0234.permutations pair_query2134.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0234 pair2134 234 2134 9 2 9 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0234 pair_query2134 holo_map009 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    59 39 17 1 3 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query3992 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 50 39 24 2 9 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query3389 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 50 59 3 24 2 26 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2663 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 59 50 3 17 1 22 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2672 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_0037 :
    rowColumnCheck integerGrams directData pair0235 37 = true :=
  row_decoded_column integerGrams directData pair0235 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair0037 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0235 pair0037 3 40 0 37 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0235.permutations
    pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData pair0235 pair0037 235 37 1 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0235
    pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 37 40 128 1 10 7 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    37 0 40 129 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0238 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 0 37 3 129 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2680
    ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 0 3 128 1 17 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2717 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0680
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0235_0104 :
    rowColumnCheck integerGrams directData pair0235 104 = true :=
  row_decoded_column integerGrams directData pair0235 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair0104 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0235 pair0104 3 40 1 38 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0235.permutations
    pair_query0104.permutations (row_hnum_of_cached_queries integerGrams directData pair0235 pair0104 235 104 1 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0235
    pair_query0104 holo_map001 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 38 40 136 1 30 27 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 38 1 40 137 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0239 ordered_query0107 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 1 38 3 137 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2681 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 38 1 3 136 1 37 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2718 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1500 (by decide +kernel) )) scalar057_01)

theorem coefficient_0235_0170 :
    rowColumnCheck integerGrams directData pair0235 170 = true :=
  row_decoded_column integerGrams directData pair0235 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair0170 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0235 pair0170 3 40 2 39 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0235.permutations
    pair_query0170.permutations (row_hnum_of_cached_queries integerGrams directData pair0235 pair0170 235 170 1 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0235
    pair_query0170 holo_map001 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 39 40 8 1 30 27 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 2 40 9 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0240 ordered_query0174 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 2 39 3 9 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2682
    ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 2 3 8 1 37 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2719 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1500
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0235_0235 :
    rowColumnCheck integerGrams directData pair0235 235 = true :=
  row_decoded_column integerGrams directData pair0235 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair0235 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0235 pair0235 3 40 3 40 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0235.permutations
    pair_query0235.permutations (row_hnum_of_cached_queries integerGrams directData pair0235 pair0235 235 235 1 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0235
    pair_query0235 holo_map001 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 40 40 0 0 3 40 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0241 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 40 3 40 1 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0241 ordered_query0241 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 40 3 1 1 13 13 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2683 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 40 3 3 0 0 40 3 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2720 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2683 (by decide +kernel) )) scalar057_06)

theorem coefficient_0235_0299 :
    rowColumnCheck integerGrams directData pair0235 299 = true :=
  row_decoded_column integerGrams directData pair0235 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair0299 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235
    pair0299 3 40 4 41 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0235.permutations pair_query0299.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0235 pair0299 235 299 1 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0235 pair_query0299 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 41 40 132 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 41 4 40 133 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0242 ordered_query0308 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 4 41 3 133 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2684 ordered_query2750 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 4 3 132 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0235_0542 :
    rowColumnCheck integerGrams directData pair0235 542 = true :=
  row_decoded_column integerGrams directData pair0235 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair0542 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235
    pair0542 3 40 8 42 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0235.permutations pair_query0542.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0235 pair0542 235 542 1 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0235 pair_query0542 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 42 40 196 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 42 8 40 197 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0243 ordered_query0576 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 8 42 3 197 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2688 ordered_query2817 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 8 3 196 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0235_0769 :
    rowColumnCheck integerGrams directData pair0235 769 = true :=
  row_decoded_column integerGrams directData pair0235 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair0769 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235
    pair0769 3 40 12 43 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0235.permutations pair_query0769.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0235 pair0769 235 769 1 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0235 pair_query0769 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 43 40 192 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 43 12 40 193 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0244 ordered_query0844 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 12 43 3 193 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2692 ordered_query2884 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 12 3 192 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0235_0980 :
    rowColumnCheck integerGrams directData pair0235 980 = true :=
  row_decoded_column integerGrams directData pair0235 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair0980 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235
    pair0980 3 40 16 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0235.permutations pair_query0980.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0235 pair0980 235 980 1 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0235 pair_query0980 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 44 40 130 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 44 16 40 131 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0245 ordered_query1112 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 16 44 3 131 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2696 ordered_query2951 mixed_map131
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44 16 3 130 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2724 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0235_1310 :
    rowColumnCheck integerGrams directData pair0235 1310 = true :=
  row_decoded_column integerGrams directData pair0235 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair1310 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235
    pair1310 3 40 23 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0235.permutations pair_query1310.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0235 pair1310 235 1310 1 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0235 pair_query1310 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 45 40 162 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 45 23 40 163 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0246 ordered_query1581 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 23 45 3 163 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2703 ordered_query3018 mixed_map163
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45 23 3 162 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2725 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0235_1591 :
    rowColumnCheck integerGrams directData pair0235 1591 = true :=
  row_decoded_column integerGrams directData pair0235 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair1591 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235
    pair1591 3 40 30 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0235.permutations pair_query1591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0235 pair1591 235 1591 1 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0235 pair_query1591 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 46 40 160 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query3122 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 46
    30 40 161 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0247 ordered_query2050 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 30 46 3 161 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2710 ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 46
    30 3 160 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2726 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0235_2078 :
    rowColumnCheck integerGrams directData pair0235 2078 = true :=
  row_decoded_column integerGrams directData pair0235 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2078 3 40 47 57 0 0 0 0 0 pair_query0235.permutations pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2078 235 2078 1 1 3 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47
    57 40 145 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0248 ordered_query3859 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 57 47 40 144 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0258 ordered_query3189 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 47 57 3 144 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2727 ordered_query3822
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 57 47 3 145 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2737 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_2098 :
    rowColumnCheck integerGrams directData pair0235 2098 = true :=
  row_decoded_column integerGrams directData pair0235 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2098 3 40 48 58 0 0 0 0 0 pair_query0235.permutations pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2098 235 2098 1 1 3 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48
    58 40 153 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query3926 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 58 48 40 152 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query3256 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 48 58 3 152 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2728 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 58 48 3 153 2 23 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2738 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_2117 :
    rowColumnCheck integerGrams directData pair0235 2117 = true :=
  row_decoded_column integerGrams directData pair0235 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2117 3 40 49 59 0 0 0 0 0 pair_query0235.permutations pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2117 235 2117 1 1 3 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 49
    59 40 25 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query3993 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 49 40 24 2 9 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query3323 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 49 59 3 24 2 27 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2729 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 59 49 3 25 2 23 18 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2739 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_2135 :
    rowColumnCheck integerGrams directData pair0235 2135 = true :=
  row_decoded_column integerGrams directData pair0235 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2135 3 40 50 60 0 0 0 0 0 pair_query0235.permutations pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2135 235 2135 1 1 3 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    60 40 17 1 3 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 50 40 16 1 3 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 60 3 16 1 33 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2730 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 50 3 17 1 23 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2740 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_2152 :
    rowColumnCheck integerGrams directData pair0235 2152 = true :=
  row_decoded_column integerGrams directData pair0235 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2152 3 40 51 61 0 0 0 0 0 pair_query0235.permutations pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2152 235 2152 1 1 3 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 51
    61 40 149 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query4127 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 51 40 148 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query3457 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 51 61 3 148 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2731 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 61 51 3 149 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2741 ordered_query3420
    mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_2168 :
    rowColumnCheck integerGrams directData pair0235 2168 = true :=
  row_decoded_column integerGrams directData pair0235 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2168 3 40 52 62 0 0 0 0 0 pair_query0235.permutations pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2168 235 2168 1 1 3 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 52
    62 40 213 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query4194 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 52 40 212 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query3524 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 52 62 3 212 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2732 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 62 52 3 213 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2742 ordered_query3487
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0235_2183 :
    rowColumnCheck integerGrams directData pair0235 2183 = true :=
  row_decoded_column integerGrams directData pair0235 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0235 pair2183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0235 pair2183 3 40 53 63 0 0 0 0 0 pair_query0235.permutations pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0235 pair2183 235 2183 1 1 3 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0235 pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 53
    63 40 209 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query4261 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 53 40 208 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query3591 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 53 63 3 208 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2733 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 63 53 3 209 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2743 ordered_query3554
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
