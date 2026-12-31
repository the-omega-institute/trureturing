/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch006.coefficient_0159_1070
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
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

theorem coefficient_0159_1070 :
    rowColumnCheck integerGrams directData pair0159 1070 = true :=
  row_decoded_column integerGrams directData pair0159 pair1070 1070 pair_query1070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair1070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0159 pair1070 2 28 18 35 0 0 0 0 0 pair_query0159.permutations pair_query1070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0159 pair1070 159 1070 238 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0159 pair_query1070 holo_map238 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 35 28 2 1 2 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 18 28 236 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 35 2 236 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1894 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 18 2 2 1 25 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0159_1208 :
    rowColumnCheck integerGrams directData pair0159 1208 = true :=
  row_decoded_column integerGrams directData pair0159 pair1208 1208 pair_query1208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair1208 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0159 pair1208 2 28 21 32 0 0 0 0 0 pair_query0159.permutations pair_query1208.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0159 pair1208 159 1208 238 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0159 pair_query1208 holo_map238 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    21 32 28 206 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 21 28 32 1 2 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 32 2 32 1 25 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 21 2 206 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1908 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0160_0160 :
    rowColumnCheck integerGrams directData pair0160 160 = true :=
  row_decoded_column integerGrams directData pair0160 pair0160 160 pair_query0160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0160 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0160 pair0160 2 29 2 29 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0160.permutations
    pair_query0160.permutations (row_hnum_of_cached_queries integerGrams directData pair0160 pair0160 160 160 234 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0160
    pair_query0160 holo_map234 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 29 29 0 0 2 29 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0163 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 29 2 29 234 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0163 ordered_query0163 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 2 29 2 234 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1945 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    29 2 2 0 0 29 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1972 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1945 (by decide +kernel) )) scalar030_06)

theorem coefficient_0160_0409 :
    rowColumnCheck integerGrams directData pair0160 409 = true :=
  row_decoded_column integerGrams directData pair0160 pair0409 409 pair_query0409.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0409 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0160 pair0409 2 29 6 28 0 0 0 0 0 pair_query0160.permutations pair_query0409.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0160 pair0409 160 409 234 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0409 holo_map234 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    28 29 4 1 2 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 28 6 29 238 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query0431 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 28 2 238 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1949 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 6 2 4 1 35 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0160_0642 :
    rowColumnCheck integerGrams directData pair0160 642 = true :=
  row_decoded_column integerGrams directData pair0160 pair0642 642 pair_query0642.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0642 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0160 pair0642 2 29 10 27 0 0 0 0 0 pair_query0160.permutations pair_query0642.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0160 pair0642 160 642 234 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0642 holo_map234 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10
    27 29 68 1 2 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 27 10 29 174 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 27 2 174 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1953 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 10 2 68 1 35 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1970 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0160_0751 :
    rowColumnCheck integerGrams directData pair0160 751 = true :=
  row_decoded_column integerGrams directData pair0160 pair0751 751 pair_query0751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0751 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0160
    pair0751 2 29 12 25 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0160.permutations pair_query0751.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0160 pair0751 160 751 234 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0751 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 25 29 200 2 1 3 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 12 29 34 1 2 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0159 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 25 2 34 1 16 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1955
    ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 12 2 200 2 12 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0160_0806 :
    rowColumnCheck integerGrams directData pair0160 806 = true :=
  row_decoded_column integerGrams directData pair0160 pair0806 806 pair_query0806.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0806 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0160 pair0806 2 29 13 26 0 0 0 0 0 pair_query0160.permutations pair_query0806.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0160 pair0806 160 806 234 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0806 holo_map234 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13
    26 29 192 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 26 13 29 42 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 26 2 42 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1956 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 13 2 192 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0873
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_0160_0856 :
    rowColumnCheck integerGrams directData pair0160 856 = true :=
  row_decoded_column integerGrams directData pair0160 pair0856 856 pair_query0856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0856 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0160
    pair0856 2 29 14 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0160.permutations pair_query0856.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0160 pair0856 160 856 234 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0856 holo_map234
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 23 29 64 1 2 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0148 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 14 29 170 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0157 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 29 14 23 2 170 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1957 ordered_query1543 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 14 2 64 1 15 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1966 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) )) scalar030_03)

theorem coefficient_0160_0909 :
    rowColumnCheck integerGrams directData pair0160 909 = true :=
  row_decoded_column integerGrams directData pair0160 pair0909 909 pair_query0909.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0909 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0160 pair0909 2 29 15 24 0 0 0 0 0 pair_query0160.permutations pair_query0909.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0160 pair0909 160 909 234 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0909 holo_map234 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 15
    24 29 72 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 24 15 29 162 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15 24 2 162 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1958 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 15 2 72 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1967 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_0160_1071 :
    rowColumnCheck integerGrams directData pair0160 1071 = true :=
  row_decoded_column integerGrams directData pair0160 pair1071 1071 pair_query1071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair1071 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0160 pair1071 2 29 18 36 0 0 0 0 0 pair_query0160.permutations pair_query1071.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0160 pair1071 160 1071 234 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0160 pair_query1071 holo_map234 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 36 29 2 1 2 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 18 29 232 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 36 2 232 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1961 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 18 2 2 1 26 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1979 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0160_1253 :
    rowColumnCheck integerGrams directData pair0160 1253 = true :=
  row_decoded_column integerGrams directData pair0160 pair1253 1253 pair_query1253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair1253 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0160 pair1253 2 29 22 32 0 0 0 0 0 pair_query0160.permutations pair_query1253.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0160 pair1253 160 1253 234 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0160 pair_query1253 holo_map234 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    22 32 29 202 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query2173 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 22 29 32 1 2 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 32 2 32 1 26 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 32 22 2 202 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1975 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0161_0032 :
    rowColumnCheck integerGrams directData pair0161 32 = true :=
  row_decoded_column integerGrams directData pair0161 pair0032 32 pair_query0032.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0032 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0161 pair0032 2 30 0 32 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0161.permutations
    pair_query0032.permutations (row_hnum_of_cached_queries integerGrams directData pair0161 pair0032 161 32 168 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0161
    pair_query0032 holo_map168 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 32 30 136 1 10 16 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    32 0 30 32 1 2 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0166 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 32 2 32 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 32 0 2 136 1 6 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2042 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0240 (by decide +kernel) )) scalar030_05)

theorem coefficient_0161_0099 :
    rowColumnCheck integerGrams directData pair0161 99 = true :=
  row_decoded_column integerGrams directData pair0161 pair0099 99 pair_query0099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0161 pair0099 2 30 1 33 0 0 0 0 0 pair_query0161.permutations pair_query0099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0161 pair0099 161 99 168 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0099 holo_map168 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    33 30 128 1 20 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 1 30 40 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 33 2 40 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2011 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 1 2 128 1 6 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2043 ordered_query0069 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_0161_0161 :
    rowColumnCheck integerGrams directData pair0161 161 = true :=
  row_decoded_column integerGrams directData pair0161 pair0161 161 pair_query0161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0161 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0161
    pair0161 2 30 2 30 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0161.permutations pair_query0161.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0161 pair0161 161 161 168 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0161 holo_map168 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 30 30 0 0 2 30 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 2 30 168 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0164 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 30 2 168 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2012
    ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 2 2 0 0 30 2 67 1
    1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2040 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2012 (by decide +kernel) )) scalar030_07)

theorem coefficient_0161_0226 :
    rowColumnCheck integerGrams directData pair0161 226 = true :=
  row_decoded_column integerGrams directData pair0161 pair0226 226 pair_query0226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0226 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0161 pair0226 2 30 3 31 0 0 0 0 0 pair_query0161.permutations pair_query0226.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0161 pair0226 161 226 168 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0226 holo_map168 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    31 30 8 1 20 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 31 3 30 160 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 31 2 160 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2013 ordered_query2079 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 3 2 8 1 6 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041
    ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_0161_0415 :
    rowColumnCheck integerGrams directData pair0161 415 = true :=
  row_decoded_column integerGrams directData pair0161 pair0415 415 pair_query0415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0415 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0161 pair0415 2 30 6 34 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0161.permutations
    pair_query0415.permutations (row_hnum_of_cached_queries integerGrams directData pair0161 pair0415 161 415 168 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0161
    pair_query0415 holo_map168 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 34 30 4 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0140 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    34 6 30 172 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0168 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 34 2 172 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2016
    ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 6 2 4 1 6 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0252
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0161_0650 :
    rowColumnCheck integerGrams directData pair0161 650 = true :=
  row_decoded_column integerGrams directData pair0161 pair0650 650 pair_query0650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0650 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0161 pair0650 2 30 10 35 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0161.permutations
    pair_query0650.permutations (row_hnum_of_cached_queries integerGrams directData pair0161 pair0650 161 650 168 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0161
    pair_query0650 holo_map168 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 35 30 68 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0144 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    35 10 30 236 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0169 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10 35 2 236 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2020
    ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 10 2 68 1 6 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0252
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0161_0869 :
    rowColumnCheck integerGrams directData pair0161 869 = true :=
  row_decoded_column integerGrams directData pair0161 pair0869 869 pair_query0869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0869 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0161 pair0869 2 30 14 36 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0161.permutations
    pair_query0869.permutations (row_hnum_of_cached_queries integerGrams directData pair0161 pair0869 161 869 168 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0161
    pair_query0869 holo_map168 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 36 30 64 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0148 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    36 14 30 232 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0170 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14 36 2 232 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2024
    ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 14 2 64 1 6 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0252
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0161_0961 :
    rowColumnCheck integerGrams directData pair0161 961 = true :=
  row_decoded_column integerGrams directData pair0161 pair0961 961 pair_query0961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0961 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0161 pair0961 2 30 16 25 0 0 0 0 0 pair_query0161.permutations pair_query0961.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0161 pair0961 161 961 168 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0961 holo_map168 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    16 25 30 138 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0150 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 25 16 30 34 1 2 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 25 2 34 1 30 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2026 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 25 16 2 138 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2035 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0161_1012 :
    rowColumnCheck integerGrams directData pair0161 1012 = true :=
  row_decoded_column integerGrams directData pair0161 pair1012 1012 pair_query1012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair1012 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0161
    pair1012 2 30 17 26 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0161.permutations pair_query1012.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0161 pair1012 161 1012 168 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0161 pair_query1012 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17 26 30 130 2 8 21 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0151 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 26 17 30 42 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0160 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 26 2 42 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2027 ordered_query1744
    mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 17 2 130 2 24 19 28 1 (-1)
    (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2036 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0161_1058 :
    rowColumnCheck integerGrams directData pair0161 1058 = true :=
  row_decoded_column integerGrams directData pair0161 pair1058 1058 pair_query1058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair1058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0161 pair1058 2 30 18 23 0 0 0 0 0 pair_query0161.permutations pair_query1058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0161 pair1058 161 1058 168 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0161 pair_query1058 holo_map168 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 23 30 2 1 2 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 23 18 30 170 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0157 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 23 2 170 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 18 2 2 1 30 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2033 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) )) scalar065_10)

theorem coefficient_0161_1107 :
    rowColumnCheck integerGrams directData pair0161 1107 = true :=
  row_decoded_column integerGrams directData pair0161 pair1107 1107 pair_query1107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair1107 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0161 pair1107 2 30 19 24 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0161.permutations
    pair_query1107.permutations (row_hnum_of_cached_queries integerGrams directData pair0161 pair1107 161 1107 168 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0161
    pair_query1107 holo_map168 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 19 24 30 10 2 8 21 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0153 ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    24 19 30 162 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0158 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 24 2 162 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2029 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    24 19 2 10 2 24 19 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2034 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0691 (by decide +kernel) )) scalar056_12)

theorem coefficient_0161_1879 :
    rowColumnCheck integerGrams directData pair0161 1879 = true :=
  row_decoded_column integerGrams directData pair0161 pair1879 1879 pair_query1879.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair1879 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0161 pair1879 2 30 39 46 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0161.permutations
    pair_query1879.permutations (row_hnum_of_cached_queries integerGrams directData pair0161 pair1879 161 1879 168 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0161
    pair_query1879 holo_map168 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 46 30 1 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0173 ordered_query3112 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 46 39 30 169 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0180 ordered_query2643 First066Data.first066_mixed_map169
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 39 46 2 169 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2049 ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 46 39 2 1 1 9 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2056 ordered_query2615 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372 (by decide +kernel) )) scalar063_03)

theorem coefficient_0161_2114 :
    rowColumnCheck integerGrams directData pair0161 2114 = true :=
  row_decoded_column integerGrams directData pair0161 pair2114 2114 pair_query2114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair2114 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0161 pair2114 2 30 49 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0161.permutations
    pair_query2114.permutations (row_hnum_of_cached_queries integerGrams directData pair0161 pair2114 161 2114 168 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0161
    pair_query2114 holo_map168 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 56 30 17 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0183 ordered_query3782 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 56 49 30 185 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0190 ordered_query3313 First066Data.first066_mixed_map185
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 49 56 2 185 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2059 ordered_query3754 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 56 49 2 17 1 9 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2066 ordered_query3285 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372 (by decide +kernel) )) scalar063_03)

theorem coefficient_0161_2249 :
    rowColumnCheck integerGrams directData pair0161 2249 = true :=
  row_decoded_column integerGrams directData pair0161 pair2249 2249 pair_query2249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair2249 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0161 pair2249 2 30 59 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0161.permutations
    pair_query2249.permutations (row_hnum_of_cached_queries integerGrams directData pair0161 pair2249 161 2249 168 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0161
    pair_query2249 holo_map168 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 66 30 16 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0193 ordered_query4452 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 66 59 30 184 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0200 ordered_query3983 First066Data.first066_mixed_map184
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 59 66 2 184 3 1 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2069 ordered_query4424 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 66 59 2 16 1 9 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2076 ordered_query3955 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372 (by decide +kernel) )) scalar063_03)

theorem coefficient_0162_0033 :
    rowColumnCheck integerGrams directData pair0162 33 = true :=
  row_decoded_column integerGrams directData pair0162 pair0033 33 pair_query0033.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0033 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair0033 2 31 0 33 0 0 0 0 0 pair_query0162.permutations pair_query0033.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair0033 162 33 160 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0033 holo_map160 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0
    33 31 136 1 10 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0436 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 0 31 40 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query0031 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 0 33 2 40 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2077 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 0 2 136 1 26 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2110 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1040 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_0098 :
    rowColumnCheck integerGrams directData pair0162 98 = true :=
  row_decoded_column integerGrams directData pair0162 pair0098 98 pair_query0098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0098 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0162 pair0098 2 31 1 32 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0162.permutations
    pair_query0098.permutations (row_hnum_of_cached_queries integerGrams directData pair0162 pair0098 162 98 160 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0162 pair_query0098 holo_map160 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 32 31 128 1 20 26 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0826 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 1 31 32 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0166 ordered_query0098 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 1 32 2 32 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2078 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 32 1 2 128 1 36 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2109 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1470 (by decide +kernel) )) scalar030_02)

theorem coefficient_0162_0162 :
    rowColumnCheck integerGrams directData pair0162 162 = true :=
  row_decoded_column integerGrams directData pair0162 pair0162 162 pair_query0162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0162 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0162 pair0162 2 31 2 31 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0162.permutations
    pair_query0162.permutations (row_hnum_of_cached_queries integerGrams directData pair0162 pair0162 162 162 160 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0162
    pair_query0162 holo_map160 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 31 31 0 0 2 31 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0165 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 31 2 31 160 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0165 ordered_query0165 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 31 2 160 2 19 19 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2079 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 31 31 2 2 0 0 31 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2108 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2079 (by decide +kernel) )) scalar047_03)

theorem coefficient_0162_0225 :
    rowColumnCheck integerGrams directData pair0162 225 = true :=
  row_decoded_column integerGrams directData pair0162 pair0225 225 pair_query0225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0225 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair0225 2 31 3 30 0 0 0 0 0 pair_query0162.permutations pair_query0225.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair0225 162 225 160 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0225 holo_map160 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    30 31 8 1 20 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0806 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 30 3 31 168 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0164 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 30 2 168 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query2012 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 3 2 8 1 16 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107
    ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0670 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_0475 :
    rowColumnCheck integerGrams directData pair0162 475 = true :=
  row_decoded_column integerGrams directData pair0162 pair0475 475 pair_query0475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0475 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair0475 2 31 7 34 0 0 0 0 0 pair_query0162.permutations pair_query0475.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair0475 162 475 160 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0475 holo_map160 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    34 31 12 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 34 7 31 172 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0004
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 34 2 172 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2084 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 7 2 12 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2111 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_0706 :
    rowColumnCheck integerGrams directData pair0162 706 = true :=
  row_decoded_column integerGrams directData pair0162 pair0706 706 pair_query0706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0706 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair0706 2 31 11 35 0 0 0 0 0 pair_query0162.permutations pair_query0706.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair0706 162 706 160 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0706 holo_map160 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    11 35 31 76 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 11 31 236 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query0768 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 11 35 2 236 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2088 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 11 2 76 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2112 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_0921 :
    rowColumnCheck integerGrams directData pair0162 921 = true :=
  row_decoded_column integerGrams directData pair0162 pair0921 921 pair_query0921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0921 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair0921 2 31 15 36 0 0 0 0 0 pair_query0162.permutations pair_query0921.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair0921 162 921 160 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0921 holo_map160 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 36 31 72 2 8 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 15 31 232 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query1036 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 15 36 2 232 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2092 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 15 2 72 2 4 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2113 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_0962 :
    rowColumnCheck integerGrams directData pair0162 962 = true :=
  row_decoded_column integerGrams directData pair0162 pair0962 962 pair_query0962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0962 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0162 pair0962 2 31 16 26 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0162.permutations
    pair_query0962.permutations (row_hnum_of_cached_queries integerGrams directData pair0162 pair0962 162 962 160 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0162
    pair_query0962 holo_map160 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 26 31 138 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0150 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 16 31 42 2 8 20 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0160 ordered_query1103 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 16 26 2 42 2 25 19 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2093
    ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 16 2 138 2 26 10 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2103 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738
    (by decide +kernel) )) scalar047_00)

theorem coefficient_0162_1011 :
    rowColumnCheck integerGrams directData pair0162 1011 = true :=
  row_decoded_column integerGrams directData pair0162 pair1011 1011 pair_query1011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair1011 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair1011 2 31 17 25 0 0 0 0 0 pair_query0162.permutations pair_query1011.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair1011 162 1011 160 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query1011 holo_map160 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    17 25 31 130 2 8 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 25 17 31 34 1 2 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query1170 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 17 25 2 34 1 31 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2094 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 17 2 130 2 27 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2102 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_1059 :
    rowColumnCheck integerGrams directData pair0162 1059 = true :=
  row_decoded_column integerGrams directData pair0162 pair1059 1059 pair_query1059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair1059 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair1059 2 31 18 24 0 0 0 0 0 pair_query0162.permutations pair_query1059.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair1059 162 1059 160 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query1059 holo_map160 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 24 31 2 1 2 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query1639 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0101 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 24 18 31 162 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 24 2 162 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2095 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 24 18 2 2 1 31 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2101 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1252 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_1106 :
    rowColumnCheck integerGrams directData pair0162 1106 = true :=
  row_decoded_column integerGrams directData pair0162 pair1106 1106 pair_query1106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair1106 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162
    pair1106 2 31 19 23 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0162.permutations pair_query1106.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0162 pair1106 162 1106 160 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0162 pair_query1106
    holo_map160 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 19 23 31 10 2 8 20 28 1 1 34243527198477718498674462165 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0153 ordered_query1572 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    23 19 31 170 2 1 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0157 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 23 2 170 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2096
    ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 23 19 2 10 2 25 19 28 1 1
    34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2100 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0162_1906 :
    rowColumnCheck integerGrams directData pair0162 1906 = true :=
  row_decoded_column integerGrams directData pair0162 pair1906 1906 pair_query1906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair1906 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair1906 2 31 40 46 0 0 0 0 0 pair_query0162.permutations pair_query1906.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair1906 162 1906 160 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query1906 holo_map160 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 46 31 9 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query3113 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 46 40 31 169 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query2711 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 40 46 2 169 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2117 ordered_query3084
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 46 40 2 9 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2123 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_2131 :
    rowColumnCheck integerGrams directData pair0162 2131 = true :=
  row_decoded_column integerGrams directData pair0162 pair2131 2131 pair_query2131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair2131 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair2131 2 31 50 56 0 0 0 0 0 pair_query0162.permutations pair_query2131.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair2131 162 2131 160 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query2131 holo_map160 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    50 56 31 25 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query3783 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 50 31 185 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query3381 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 50 56 2 185 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2127 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 56 50 2 25 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2133 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0162_2256 :
    rowColumnCheck integerGrams directData pair0162 2256 = true :=
  row_decoded_column integerGrams directData pair0162 pair2256 2256 pair_query2256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair2256 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0162 pair2256 2 31 60 66 0 0 0 0 0 pair_query0162.permutations pair_query2256.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0162 pair2256 162 2256 160 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0162 pair_query2256 holo_map160 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 66 31 24 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query4453 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 60 31 184 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query4051 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 60 66 2 184 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2137 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 66 60 2 24 2 7 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2143 ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_0030 :
    rowColumnCheck integerGrams directData pair0163 30 = true :=
  row_decoded_column integerGrams directData pair0163 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0030 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0163 pair0030 2 32 0 30 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0163.permutations
    pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData pair0163 pair0030 163 30 32 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0163
    pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 30 32 136 1 10 6 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    30 0 32 168 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0164 ordered_query0032 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 30 2 168 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query2144 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 30 0 2 136 1 16 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2174 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0640 (by decide +kernel) )) scalar057_05)

theorem coefficient_0163_0097 :
    rowColumnCheck integerGrams directData pair0163 97 = true :=
  row_decoded_column integerGrams directData pair0163 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0097 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0163 pair0097 2 32 1 31 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0163.permutations
    pair_query0097.permutations (row_hnum_of_cached_queries integerGrams directData pair0163 pair0097 163 97 32 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0163
    pair_query0097 holo_map032 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 31 32 128 1 20 36 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0836 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 31 1 32 160 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0165 ordered_query0099
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 1 31 2 160 2 18 19 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2145 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 1 2 128 1 26 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2175
    ordered_query0069 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1070 (by decide +kernel) )) scalar057_01)

theorem coefficient_0163_0163 :
    rowColumnCheck integerGrams directData pair0163 163 = true :=
  row_decoded_column integerGrams directData pair0163 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0163 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0163 pair0163 2 32 2 32 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0163.permutations
    pair_query0163.permutations (row_hnum_of_cached_queries integerGrams directData pair0163 pair0163 163 163 32 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0163
    pair_query0163 holo_map032 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 32 32 0 0 2 32 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0166 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 32 2 32 32 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0166 ordered_query0166 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 2 32 2 32 1 12 12 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2146 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 32 2 2 0 0 32 2 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2176 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2146 (by decide +kernel) )) scalar057_06)

theorem coefficient_0163_0228 :
    rowColumnCheck integerGrams directData pair0163 228 = true :=
  row_decoded_column integerGrams directData pair0163 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0228 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0163 pair0228 2 32 3 33 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0163.permutations
    pair_query0228.permutations (row_hnum_of_cached_queries integerGrams directData pair0163 pair0228 163 228 32 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0163
    pair_query0228 holo_map032 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 33 32 8 1 20 36 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0836 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 3 32 40 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0167 ordered_query0233 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 3 33 2 40 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query2147 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 33 3 2 8 1 26 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2177 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1070 (by decide +kernel) )) scalar057_01)

theorem coefficient_0163_0292 :
    rowColumnCheck integerGrams directData pair0163 292 = true :=
  row_decoded_column integerGrams directData pair0163 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163
    pair0292 2 32 4 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0163.permutations pair_query0292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0163 pair0292 163 292 32 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0292 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 34 32 140 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 34 4 32 172 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0168 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 32 4 34 2 172 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2148 ordered_query2280 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 4 2 140 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2178 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0163_0535 :
    rowColumnCheck integerGrams directData pair0163 535 = true :=
  row_decoded_column integerGrams directData pair0163 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0535 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163
    pair0535 2 32 8 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0163.permutations pair_query0535.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0163 pair0535 163 535 32 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0535 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 35 32 204 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 35 8 32 236 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0169 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 32 8 35 2 236 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2152 ordered_query2347 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 8 2 204 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2179 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0163_0762 :
    rowColumnCheck integerGrams directData pair0163 762 = true :=
  row_decoded_column integerGrams directData pair0163 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0762 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163
    pair0762 2 32 12 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0163.permutations pair_query0762.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0163 pair0762 163 762 32 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0762 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 36 32 200 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 36 12 32 232 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0170 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 32 12 36 2 232 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2156 ordered_query2414 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 12 2 200 2 4 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2180 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_0163_0959 :
    rowColumnCheck integerGrams directData pair0163 959 = true :=
  row_decoded_column integerGrams directData pair0163 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair0959 2 32 16 23 0 0 0 0 0 pair_query0163.permutations pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair0959 163 959 32 1 2 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    16 23 32 138 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0150 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 23 16 32 170 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0157 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 23 2 170 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2160 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 16 2 138 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2167 ordered_query1074 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_1010 :
    rowColumnCheck integerGrams directData pair0163 1010 = true :=
  row_decoded_column integerGrams directData pair0163 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair1010 2 32 17 24 0 0 0 0 0 pair_query0163.permutations pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair1010 163 1010 32 1 2 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    17 24 32 130 2 8 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 24 17 32 162 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 24 2 162 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2161 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 24 17 2 130 2 26 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2168 ordered_query1141
    mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_1060 :
    rowColumnCheck integerGrams directData pair0163 1060 = true :=
  row_decoded_column integerGrams directData pair0163 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair1060 2 32 18 25 0 0 0 0 0 pair_query0163.permutations pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair1060 163 1060 32 1 2 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 25 32 2 1 2 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 25 18 32 34 1 2 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 18 25 2 34 1 32 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2162 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 25 18 2 2 1 32 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2169 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_1109 :
    rowColumnCheck integerGrams directData pair0163 1109 = true :=
  row_decoded_column integerGrams directData pair0163 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair1109 2 32 19 26 0 0 0 0 0 pair_query0163.permutations pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair1109 163 1109 32 1 2 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 26 32 10 2 8 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 26 19 32 42 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 26 2 42 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2163 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 19 2 10 2 26 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2170 ordered_query1275 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_1157 :
    rowColumnCheck integerGrams directData pair0163 1157 = true :=
  row_decoded_column integerGrams directData pair0163 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair1157 2 32 20 27 0 0 0 0 0 pair_query0163.permutations pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair1157 163 1157 32 1 2 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    20 27 32 142 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 27 20 32 174 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 27 2 174 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2164 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 20 2 142 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2171 ordered_query1342 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_1204 :
    rowColumnCheck integerGrams directData pair0163 1204 = true :=
  row_decoded_column integerGrams directData pair0163 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair1204 2 32 21 28 0 0 0 0 0 pair_query0163.permutations pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair1204 163 1204 32 1 2 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    21 28 32 206 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 28 21 32 238 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query1439 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 28 2 238 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2165 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 28 21 2 206 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2172 ordered_query1409 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_1250 :
    rowColumnCheck integerGrams directData pair0163 1250 = true :=
  row_decoded_column integerGrams directData pair0163 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1250 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair1250 2 32 22 29 0 0 0 0 0 pair_query0163.permutations pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair1250 163 1250 32 1 2 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    22 29 32 202 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 29 22 32 234 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 29 2 234 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2166 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 22 2 202 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2173 ordered_query1476 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_1822 :
    rowColumnCheck integerGrams directData pair0163 1822 = true :=
  row_decoded_column integerGrams directData pair0163 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1822 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163
    pair1822 2 32 37 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0163.permutations pair_query1822.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0163 pair1822 163 1822 32 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1822 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 46 32 137 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0171 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 46 37 32 169 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0180 ordered_query2511 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 37 46 2 169 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2181
    ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 46 37 2 137 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2190 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0163_2003 :
    rowColumnCheck integerGrams directData pair0163 2003 = true :=
  row_decoded_column integerGrams directData pair0163 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2003 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair2003 2 32 44 45 0 0 0 0 0 pair_query0163.permutations pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair2003 163 2003 32 1 2 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    44 45 32 139 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query3047 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 45 44 32 171 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query2980 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 44 45 2 171 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2188 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 45 44 2 139 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2189 ordered_query2950 mixed_map139
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_2077 :
    rowColumnCheck integerGrams directData pair0163 2077 = true :=
  row_decoded_column integerGrams directData pair0163 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2077 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163
    pair2077 2 32 47 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0163.permutations pair_query2077.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0163 pair2077 163 2077 32 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2077 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 56 32 153 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0181 ordered_query3784 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 56 47 32 185 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0190 ordered_query3181 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 47 56 2 185 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2191
    ordered_query3754 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 56 47 2 153 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2200 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0163_2188 :
    rowColumnCheck integerGrams directData pair0163 2188 = true :=
  row_decoded_column integerGrams directData pair0163 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair2188 2 32 54 55 0 0 0 0 0 pair_query0163.permutations pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair2188 163 2188 32 1 2 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    54 55 32 155 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query3717 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 54 32 187 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query3650 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 54 55 2 187 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2198 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 55 54 2 155 3 6 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2199 ordered_query3620 mixed_map155
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0163_2232 :
    rowColumnCheck integerGrams directData pair0163 2232 = true :=
  row_decoded_column integerGrams directData pair0163 pair2232 2232 pair_query2232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2232 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163
    pair2232 2 32 57 66 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0163.permutations pair_query2232.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0163 pair2232 163 2232 32 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2232 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 66 32 152 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0191 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 66
    57 32 184 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0200 ordered_query3851 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 57 66 2 184 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2201 ordered_query4424 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 66
    57 2 152 2 7 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2210 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0163_2273 :
    rowColumnCheck integerGrams directData pair0163 2273 = true :=
  row_decoded_column integerGrams directData pair0163 pair2273 2273 pair_query2273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0163 pair2273 2 32 64 65 0 0 0 0 0 pair_query0163.permutations pair_query2273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0163 pair2273 163 2273 32 1 2 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2273 holo_map032 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    64 65 32 154 3 0 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query4387 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 64 32 186 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query4320 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 64 65 2 186 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2208 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 65 64 2 154 3 6 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2209 ordered_query4290 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_0031 :
    rowColumnCheck integerGrams directData pair0164 31 = true :=
  row_decoded_column integerGrams directData pair0164 pair0031 31 pair_query0031.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0031 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair0031 2 33 0 31 0 0 0 0 0 pair_query0164.permutations pair_query0031.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair0031 164 31 40 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0031 holo_map040 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 31
    33 136 1 10 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0426 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 31 0 33 160 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query0033 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 31 2 160 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2211 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 0 2 136 1 36 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2242 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1440 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_0096 :
    rowColumnCheck integerGrams directData pair0164 96 = true :=
  row_decoded_column integerGrams directData pair0164 pair0096 96 pair_query0096.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0096 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair0096 2 33 1 30 0 0 0 0 0 pair_query0164.permutations pair_query0096.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair0096 164 96 40 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0096 holo_map040 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 30
    33 128 1 20 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0806 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 30 1 33 168 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0164 ordered_query0100 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 1 30 2 168 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2212 ordered_query2012
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 1 2 128 1 16 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2241 ordered_query0069 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0670 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_0164 :
    rowColumnCheck integerGrams directData pair0164 164 = true :=
  row_decoded_column integerGrams directData pair0164 pair0164 164 pair_query0164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0164 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0164 pair0164 2 33 2 33 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0164.permutations
    pair_query0164.permutations (row_hnum_of_cached_queries integerGrams directData pair0164 pair0164 164 164 40 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0164
    pair_query0164 holo_map040 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 33 33 0 0 2 33 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0167 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 33 2 33 40 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0167 ordered_query0167 First066Data.first066_mixed_map040
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 2 33 2 40 2 19 19 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2213 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 33 2 2 0 0 33 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2244 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2213 (by decide +kernel) )) scalar047_03)

theorem coefficient_0164_0227 :
    rowColumnCheck integerGrams directData pair0164 227 = true :=
  row_decoded_column integerGrams directData pair0164 pair0227 227 pair_query0227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0227 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0164 pair0227 2 33 3 32 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0164.permutations
    pair_query0227.permutations (row_hnum_of_cached_queries integerGrams directData pair0164 pair0227 164 227 40 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0164
    pair_query0227 holo_map040 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 32 33 8 1 20 26 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0826 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    32 3 33 32 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0166 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 3 32 2 32 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query2214 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 32 3 2 8 1 36 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2243 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1470 (by decide +kernel) )) scalar030_02)

theorem coefficient_0164_0354 :
    rowColumnCheck integerGrams directData pair0164 354 = true :=
  row_decoded_column integerGrams directData pair0164 pair0354 354 pair_query0354.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0354 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair0354 2 33 5 34 0 0 0 0 0 pair_query0164.permutations pair_query0354.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair0354 164 354 40 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0354 holo_map040 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 34
    33 132 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 5 33 172 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 34 2 172 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2216 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 5 2 132 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2245 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_0593 :
    rowColumnCheck integerGrams directData pair0164 593 = true :=
  row_decoded_column integerGrams directData pair0164 pair0593 593 pair_query0593.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0593 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair0593 2 33 9 35 0 0 0 0 0 pair_query0164.permutations pair_query0593.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair0593 164 593 40 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0593 holo_map040 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 35
    33 196 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 9 33 236 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query0636 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 9 35 2 236 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2220 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 9 2 196 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2246 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_0816 :
    rowColumnCheck integerGrams directData pair0164 816 = true :=
  row_decoded_column integerGrams directData pair0164 pair0816 816 pair_query0816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0816 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair0816 2 33 13 36 0 0 0 0 0 pair_query0164.permutations pair_query0816.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair0816 164 816 40 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0816 holo_map040 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13 36
    33 192 2 8 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 13 33 232 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 36 2 232 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2224 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 13 2 192 2 4 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2247 ordered_query0873 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_0960 :
    rowColumnCheck integerGrams directData pair0164 960 = true :=
  row_decoded_column integerGrams directData pair0164 pair0960 960 pair_query0960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0960 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164
    pair0960 2 33 16 24 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0164.permutations pair_query0960.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0164 pair0960 164 960 40 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0960 holo_map040
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 24 33 138 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24 16 33 162 2 8 20 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0158 ordered_query1105 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 24 2 162 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2227 ordered_query1610
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 16 2 138 2 27 10 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2235 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) )) scalar047_01)

theorem coefficient_0164_1009 :
    rowColumnCheck integerGrams directData pair0164 1009 = true :=
  row_decoded_column integerGrams directData pair0164 pair1009 1009 pair_query1009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair1009 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0164 pair1009 2 33 17 23 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0164.permutations
    pair_query1009.permutations (row_hnum_of_cached_queries integerGrams directData pair0164 pair1009 164 1009 40 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0164
    pair_query1009 holo_map040 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17 23 33 130 2 8 20 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0151 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    23 17 33 170 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0157 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 23 2 170 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2228
    ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 23 17 2 130 2 25 19 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2234 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0164_1061 :
    rowColumnCheck integerGrams directData pair0164 1061 = true :=
  row_decoded_column integerGrams directData pair0164 pair1061 1061 pair_query1061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair1061 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair1061 2 33 18 26 0 0 0 0 0 pair_query0164.permutations pair_query1061.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair1061 164 1061 40 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query1061 holo_map040 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 26 33 2 1 2 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 26 18 33 42 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 26 2 42 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2229 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 26 18 2 2 1 33 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2237 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0164_1108 :
    rowColumnCheck integerGrams directData pair0164 1108 = true :=
  row_decoded_column integerGrams directData pair0164 pair1108 1108 pair_query1108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair1108 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0164 pair1108 2 33 19 25 0 0 0 0 0 pair_query0164.permutations pair_query1108.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0164 pair1108 164 1108 40 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0164 pair_query1108 holo_map040 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 25 33 10 2 8 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 25 19 33 34 1 2 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 19 25 2 34 1 33 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2230 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 25 19 2 10 2 27 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2236 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
