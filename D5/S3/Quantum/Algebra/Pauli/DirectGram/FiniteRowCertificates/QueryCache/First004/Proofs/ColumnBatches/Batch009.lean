/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch009.coefficient_0306_1866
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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

theorem coefficient_0306_1866 :
    rowColumnCheck integerGrams directData pair0306 1866 = true :=
  row_decoded_column integerGrams directData pair0306 pair1866 1866 pair_query1866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair1866 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0306 pair1866 4 48 38 61 0 0 0 0 0 pair_query0306.permutations pair_query1866.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0306 pair1866 306 1866 29 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0306 pair_query1866 holo_map029 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 38
    61 48 13 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query4135 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 61 38 48 16 1 4 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query2594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 61 4 16 1 21 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3254 ordered_query4091 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 61 38 4 13 3 14 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3277
    ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0306_1944 :
    rowColumnCheck integerGrams directData pair0306 1944 = true :=
  row_decoded_column integerGrams directData pair0306 pair1944 1944 pair_query1944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair1944 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0306 pair1944 4 48 41 58 0 0 0 0 0 pair_query0306.permutations pair_query1944.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0306 pair1944 306 1944 29 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0306 pair_query1944 holo_map029 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    58 48 1 1 4 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0191 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 58 41 48 28 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query2795 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 41 58 4 28 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3257 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 41 4 1 1 21 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3274 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0854 (by decide +kernel) )) scalar065_10)

theorem coefficient_0307_0182 :
    rowColumnCheck integerGrams directData pair0307 182 = true :=
  row_decoded_column integerGrams directData pair0307 pair0182 182 pair_query0182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0182 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0307
    pair0182 4 49 2 51 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0307.permutations pair_query0182.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0307 pair0182 307 182 157 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0182 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 51 49 140 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 2 49 17 1 4 2 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0319 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 51 4 17 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3285
    ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 2 4 140 2 6 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0307_0307 :
    rowColumnCheck integerGrams directData pair0307 307 = true :=
  row_decoded_column integerGrams directData pair0307 pair0307 307 pair_query0307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0307 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0307 pair0307 4 49 4 49 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0307.permutations
    pair_query0307.permutations (row_hnum_of_cached_queries integerGrams directData pair0307 pair0307 307 307 157 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0307
    pair_query0307 holo_map157 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 49 49 0 0 4 49 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0317 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 49 4 49 157 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0317 ordered_query0317 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 4 49 4 157 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3287 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    49 4 4 0 0 49 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3332 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3287 (by decide +kernel) )) scalar030_06)

theorem coefficient_0307_0370 :
    rowColumnCheck integerGrams directData pair0307 370 = true :=
  row_decoded_column integerGrams directData pair0307 pair0370 370 pair_query0370.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0370 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0307 pair0370 4 49 5 50 0 0 0 0 0 pair_query0307.permutations pair_query0370.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0307 pair0370 307 370 157 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0370 holo_map157 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    50 49 8 1 1 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 50 5 49 149 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query0384 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 5 50 4 149 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3288 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 5 4 8 1 28 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3333 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0307_0428 :
    rowColumnCheck integerGrams directData pair0307 428 = true :=
  row_decoded_column integerGrams directData pair0307 pair0428 428 pair_query0428.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0428 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0307
    pair0428 4 49 6 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0307.permutations pair_query0428.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0307 pair0428 307 428 157 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0428 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 47 49 136 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0274 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 6 49 21 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0315 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 6 47 4 21 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3289 ordered_query3153 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 6 4 136 1 18 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3330 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0307_0489 :
    rowColumnCheck integerGrams directData pair0307 489 = true :=
  row_decoded_column integerGrams directData pair0307 pair0489 489 pair_query0489.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0489 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0307 pair0489 4 49 7 48 0 0 0 0 0 pair_query0307.permutations pair_query0489.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0307 pair0489 307 489 157 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0489 holo_map157 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7
    48 49 128 1 1 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 48 7 49 29 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query0518 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 7 48 4 29 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3290 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 7 4 128 1 28 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0473 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1131 (by decide +kernel) )) scalar065_10)

theorem coefficient_0307_0668 :
    rowColumnCheck integerGrams directData pair0307 668 = true :=
  row_decoded_column integerGrams directData pair0307 pair0668 668 pair_query0668.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0668 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0307 pair0668 4 49 10 53 0 0 0 0 0 pair_query0307.permutations pair_query0668.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0307 pair0668 307 668 157 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0668 holo_map157 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 53
    49 200 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 10 49 85 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 53 4 85 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3293 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 10 4 200 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0674 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0307_0885 :
    rowColumnCheck integerGrams directData pair0307 885 = true :=
  row_decoded_column integerGrams directData pair0307 pair0885 885 pair_query0885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0885 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0307 pair0885 4 49 14 52 0 0 0 0 0 pair_query0307.permutations pair_query0885.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0307 pair0885 307 885 157 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0885 holo_map157 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 52
    49 204 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 14 49 81 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 52 4 81 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3297 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 14 4 204 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0942 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0307_1894 :
    rowColumnCheck integerGrams directData pair0307 1894 = true :=
  row_decoded_column integerGrams directData pair0307 pair1894 1894 pair_query1894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair1894 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0307 pair1894 4 49 39 61 0 0 0 0 0 pair_query0307.permutations pair_query1894.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0307 pair1894 307 1894 157 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0307 pair_query1894 holo_map157 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    39 61 49 141 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 39 49 16 1 4 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 61 4 16 1 22 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3322 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 61 39 4 141 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3344 ordered_query2617 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0307_1945 :
    rowColumnCheck integerGrams directData pair0307 1945 = true :=
  row_decoded_column integerGrams directData pair0307 pair1945 1945 pair_query1945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair1945 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0307 pair1945 4 49 41 59 0 0 0 0 0 pair_query0307.permutations pair_query1945.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0307 pair1945 307 1945 157 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0307 pair_query1945 holo_map157 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 59 49 1 1 4 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 59 41 49 156 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query2796 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 41 59 4 156 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3324 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 41 4 1 1 22 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3342 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )) scalar065_10)

theorem coefficient_0308_0246 :
    rowColumnCheck integerGrams directData pair0308 246 = true :=
  row_decoded_column integerGrams directData pair0308 pair0246 246 pair_query0246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0246 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0308
    pair0246 4 50 3 51 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0308.permutations pair_query0246.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0308 pair0246 308 246 149 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0246 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 51 50 132 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 3 50 17 1 4 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0319 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 51 4 17 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3353
    ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 3 4 132 2 6 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0308_0308 :
    rowColumnCheck integerGrams directData pair0308 308 = true :=
  row_decoded_column integerGrams directData pair0308 pair0308 308 pair_query0308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0308 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0308 pair0308 4 50 4 50 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0308.permutations
    pair_query0308.permutations (row_hnum_of_cached_queries integerGrams directData pair0308 pair0308 308 308 149 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0308
    pair_query0308 holo_map149 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 50 50 0 0 4 50 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0318 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 50 4 50 149 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0318 ordered_query0318 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 4 50 4 149 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3354 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    50 4 4 0 0 50 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3400 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3354 (by decide +kernel) )) scalar030_06)

theorem coefficient_0308_0369 :
    rowColumnCheck integerGrams directData pair0308 369 = true :=
  row_decoded_column integerGrams directData pair0308 pair0369 369 pair_query0369.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0369 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0308 pair0369 4 50 5 49 0 0 0 0 0 pair_query0308.permutations pair_query0369.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0308 pair0369 308 369 149 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0369 holo_map149 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5
    49 50 8 1 1 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0273 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 49 5 50 157 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query0385 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 5 49 4 157 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3355 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 5 4 8 1 38 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399 ordered_query0339 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0308_0429 :
    rowColumnCheck integerGrams directData pair0308 429 = true :=
  row_decoded_column integerGrams directData pair0308 pair0429 429 pair_query0429.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0429 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0308 pair0429 4 50 6 48 0 0 0 0 0 pair_query0308.permutations pair_query0429.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0308 pair0429 308 429 149 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0429 holo_map149 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6
    48 50 136 1 1 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 48 6 50 29 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query0452 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 6 48 4 29 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3356 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 6 4 136 1 38 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3398 ordered_query0406 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0308_0488 :
    rowColumnCheck integerGrams directData pair0308 488 = true :=
  row_decoded_column integerGrams directData pair0308 pair0488 488 pair_query0488.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0488 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0308
    pair0488 4 50 7 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0308.permutations pair_query0488.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0308 pair0488 308 488 149 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0488 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 47 50 128 1 1 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0275 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47 7 50 21 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0315 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 7 47 4 21 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3357 ordered_query3153 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 7 4 128 1 18 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3397 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0731 (by decide +kernel) )) scalar030_03)

theorem coefficient_0308_0724 :
    rowColumnCheck integerGrams directData pair0308 724 = true :=
  row_decoded_column integerGrams directData pair0308 pair0724 724 pair_query0724.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0724 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0308 pair0724 4 50 11 53 0 0 0 0 0 pair_query0308.permutations pair_query0724.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0308 pair0724 308 724 149 3 1 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0724 holo_map149 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 53
    50 192 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 11 50 85 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 53 4 85 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3361 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 11 4 192 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0741 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) )) scalar065_10)

theorem coefficient_0308_0937 :
    rowColumnCheck integerGrams directData pair0308 937 = true :=
  row_decoded_column integerGrams directData pair0308 pair0937 937 pair_query0937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0937 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0308 pair0937 4 50 15 52 0 0 0 0 0 pair_query0308.permutations pair_query0937.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0308 pair0937 308 937 149 3 1 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0937 holo_map149 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15 52
    50 196 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 15 50 81 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 52 4 81 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3365 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 15 4 196 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3402 ordered_query1009 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

theorem coefficient_0308_1921 :
    rowColumnCheck integerGrams directData pair0308 1921 = true :=
  row_decoded_column integerGrams directData pair0308 pair1921 1921 pair_query1921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair1921 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0308 pair1921 4 50 40 61 0 0 0 0 0 pair_query0308.permutations pair_query1921.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0308 pair1921 308 1921 149 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0308 pair_query1921 holo_map149 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    40 61 50 133 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query4137 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 40 50 16 1 4 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 61 4 16 1 23 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3390 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 61 40 4 133 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3411 ordered_query2684 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0308_1946 :
    rowColumnCheck integerGrams directData pair0308 1946 = true :=
  row_decoded_column integerGrams directData pair0308 pair1946 1946 pair_query1946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair1946 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0308 pair1946 4 50 41 60 0 0 0 0 0 pair_query0308.permutations pair_query1946.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0308 pair1946 308 1946 149 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0308 pair_query1946 holo_map149 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 60 50 1 1 4 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 60 41 50 148 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query2797 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 41 60 4 148 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3391 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 41 4 1 1 23 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3410 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0934 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_0047 :
    rowColumnCheck integerGrams directData pair0309 47 = true :=
  row_decoded_column integerGrams directData pair0309 pair0047 47 pair_query0047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0047 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0309 pair0047 4 51 0 47 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0309.permutations
    pair_query0047.permutations (row_hnum_of_cached_queries integerGrams directData pair0309 pair0047 309 47 17 1 4 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0309
    pair_query0047 holo_map017 holo_dim1 holo_nums1 entry_holo1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 47 51 4 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0268 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    47 0 51 21 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0315 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 47 4 21 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3417
    ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 0 4 4 1 18 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3464 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0309_0114 :
    rowColumnCheck integerGrams directData pair0309 114 = true :=
  row_decoded_column integerGrams directData pair0309 pair0114 114 pair_query0114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0114 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309
    pair0114 4 51 1 48 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0309.permutations pair_query0114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0309 pair0114 309 114 17 1 4 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0114 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 48 51 12 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0269 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 48 1 51 29 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0316 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 1 48 4 29 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3418 ordered_query3220 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 1 4 12 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0309_0180 :
    rowColumnCheck integerGrams directData pair0309 180 = true :=
  row_decoded_column integerGrams directData pair0309 pair0180 180 pair_query0180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0180 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309
    pair0180 4 51 2 49 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0309.permutations pair_query0180.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0309 pair0180 309 180 17 1 4 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0180 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 2 49 51 140 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0270 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 49 2 51 157 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0317 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 2 49 4 157 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3419 ordered_query3287 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 2 4 140 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0309_0245 :
    rowColumnCheck integerGrams directData pair0309 245 = true :=
  row_decoded_column integerGrams directData pair0309 pair0245 245 pair_query0245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0245 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309
    pair0245 4 51 3 50 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0309.permutations pair_query0245.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0309 pair0245 309 245 17 1 4 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0245 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 3 50 51 132 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0271 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 50 3 51 149 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0318 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 3 50 4 149 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3420 ordered_query3354 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 3 4 132 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_0309_0309 :
    rowColumnCheck integerGrams directData pair0309 309 = true :=
  row_decoded_column integerGrams directData pair0309 pair0309 309 pair_query0309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0309 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0309 pair0309 4 51 4 51 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0309.permutations
    pair_query0309.permutations (row_hnum_of_cached_queries integerGrams directData pair0309 pair0309 309 309 17 1 4 4 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0309
    pair_query0309 holo_map017 holo_dim1 holo_nums1 entry_holo1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 51 51 0 0 4 51 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 51 4 51 17 1 4 4 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0319 ordered_query0319 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 51 4 17 1 14 14 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3421 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0574 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 51 4 4 0 0 51 4 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3468 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3421 (by decide +kernel) )) scalar057_06)

theorem coefficient_0309_0552 :
    rowColumnCheck integerGrams directData pair0309 552 = true :=
  row_decoded_column integerGrams directData pair0309 pair0552 552 pair_query0552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0552 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0309 pair0552 4 51 8 52 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0309.permutations
    pair_query0552.permutations (row_hnum_of_cached_queries integerGrams directData pair0309 pair0552 309 552 17 1 4 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0309
    pair_query0552 holo_map017 holo_dim1 holo_nums1 entry_holo1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 52 51 64 1 30 28 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0276 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 8 51 81 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0320 ordered_query0587 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 52 4 81 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3425 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 52 8 4 64 1 38 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3469 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540 (by decide +kernel) )) scalar057_01)

theorem coefficient_0309_0779 :
    rowColumnCheck integerGrams directData pair0309 779 = true :=
  row_decoded_column integerGrams directData pair0309 pair0779 779 pair_query0779.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0779 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0309 pair0779 4 51 12 53 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0309.permutations
    pair_query0779.permutations (row_hnum_of_cached_queries integerGrams directData pair0309 pair0779 309 779 17 1 4 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0309
    pair_query0779 holo_map017 holo_dim1 holo_nums1 entry_holo1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 53 51 68 1 20 38 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0280 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0838 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 12 51 85 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0321 ordered_query0855 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 53 4 85 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3429 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 53 12 4 68 1 28 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3470 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1150 (by decide +kernel) )) scalar057_01)

theorem coefficient_0309_0990 :
    rowColumnCheck integerGrams directData pair0309 990 = true :=
  row_decoded_column integerGrams directData pair0309 pair0990 990 pair_query0990.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0990 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309
    pair0990 4 51 16 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0309.permutations pair_query0990.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0309 pair0990 309 990 17 1 4 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0990 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 54 51 6 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 54 16 51 23 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0322 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 16 54 4 23 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3433 ordered_query3622 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 16 4 6 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3471 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0309_1320 :
    rowColumnCheck integerGrams directData pair0309 1320 = true :=
  row_decoded_column integerGrams directData pair0309 pair1320 1320 pair_query1320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1320 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309
    pair1320 4 51 23 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0309.permutations pair_query1320.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0309 pair1320 309 1320 17 1 4 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1320 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 55 51 38 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 55 23 51 55 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0323 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 23 55 4 55 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3440 ordered_query3689 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 23 4 38 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3472 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0309_1601 :
    rowColumnCheck integerGrams directData pair0309 1601 = true :=
  row_decoded_column integerGrams directData pair0309 pair1601 1601 pair_query1601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1601 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309
    pair1601 4 51 30 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0309.permutations pair_query1601.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0309 pair1601 309 1601 17 1 4 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1601 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 56 51 36 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0298 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 56
    30 51 53 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0324 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 30 56 4 53 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3447 ordered_query3756 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56
    30 4 36 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3473 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0309_1833 :
    rowColumnCheck integerGrams directData pair0309 1833 = true :=
  row_decoded_column integerGrams directData pair0309 pair1833 1833 pair_query1833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1833 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair1833 4 51 37 57 0 0 0 0 0 pair_query0309.permutations pair_query1833.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair1833 309 1833 17 1 4 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1833 holo_map017 holo_dim1 holo_nums1 entry_holo1_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    37 57 51 5 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0305 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 57 37 51 20 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0325 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 57 4 20 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query3823
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 57 37 4 5 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3474 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_1863 :
    rowColumnCheck integerGrams directData pair0309 1863 = true :=
  row_decoded_column integerGrams directData pair0309 pair1863 1863 pair_query1863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair1863 4 51 38 58 0 0 0 0 0 pair_query0309.permutations pair_query1863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair1863 309 1863 17 1 4 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1863 holo_map017 holo_dim1 holo_nums1 entry_holo1_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    38 58 51 13 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 58 38 51 28 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 58 4 28 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3455 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 58 38 4 13 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3475 ordered_query2550 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_1892 :
    rowColumnCheck integerGrams directData pair0309 1892 = true :=
  row_decoded_column integerGrams directData pair0309 pair1892 1892 pair_query1892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1892 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair1892 4 51 39 59 0 0 0 0 0 pair_query0309.permutations pair_query1892.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair1892 309 1892 17 1 4 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1892 holo_map017 holo_dim1 holo_nums1 entry_holo1_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    39 59 51 141 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 59 39 51 156 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 59 4 156 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3456 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 59 39 4 141 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3476 ordered_query2617 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_1920 :
    rowColumnCheck integerGrams directData pair0309 1920 = true :=
  row_decoded_column integerGrams directData pair0309 pair1920 1920 pair_query1920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair1920 4 51 40 60 0 0 0 0 0 pair_query0309.permutations pair_query1920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair1920 309 1920 17 1 4 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1920 holo_map017 holo_dim1 holo_nums1 entry_holo1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    40 60 51 133 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 60 40 51 148 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 60 4 148 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3457 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 60 40 4 133 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3477 ordered_query2684 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_1947 :
    rowColumnCheck integerGrams directData pair0309 1947 = true :=
  row_decoded_column integerGrams directData pair0309 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair1947 4 51 41 61 0 0 0 0 0 pair_query0309.permutations pair_query1947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair1947 309 1947 17 1 4 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1947 holo_map017 holo_dim1 holo_nums1 entry_holo1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 61 51 1 1 4 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 41 51 16 1 4 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 61 4 16 1 24 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0974 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 41 4 1 1 24 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3478 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0974 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_1973 :
    rowColumnCheck integerGrams directData pair0309 1973 = true :=
  row_decoded_column integerGrams directData pair0309 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1973 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair1973 4 51 42 62 0 0 0 0 0 pair_query0309.permutations pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair1973 309 1973 17 1 4 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    42 62 51 65 2 9 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 42 51 80 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 62 4 80 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3459 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 62 42 4 65 2 23 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3479 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_1998 :
    rowColumnCheck integerGrams directData pair0309 1998 = true :=
  row_decoded_column integerGrams directData pair0309 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1998 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair1998 4 51 43 63 0 0 0 0 0 pair_query0309.permutations pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair1998 309 1998 17 1 4 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    43 63 51 69 2 8 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 43 51 84 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 63 4 84 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3460 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63 43 4 69 2 22 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3480 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_2022 :
    rowColumnCheck integerGrams directData pair0309 2022 = true :=
  row_decoded_column integerGrams directData pair0309 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair2022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair2022 4 51 44 64 0 0 0 0 0 pair_query0309.permutations pair_query2022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair2022 309 2022 17 1 4 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query2022 holo_map017 holo_dim1 holo_nums1 entry_holo1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    44 64 51 7 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query4339 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 44 51 22 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query2999 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 44 64 4 22 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3461 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 64 44 4 7 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3481 ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_2045 :
    rowColumnCheck integerGrams directData pair0309 2045 = true :=
  row_decoded_column integerGrams directData pair0309 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair2045 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair2045 4 51 45 65 0 0 0 0 0 pair_query0309.permutations pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair2045 309 2045 17 1 4 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    45 65 51 39 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query4406 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 45 51 54 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 45 65 4 54 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3462 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 65 45 4 39 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3482 ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0309_2067 :
    rowColumnCheck integerGrams directData pair0309 2067 = true :=
  row_decoded_column integerGrams directData pair0309 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair2067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0309 pair2067 4 51 46 66 0 0 0 0 0 pair_query0309.permutations pair_query2067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0309 pair2067 309 2067 17 1 4 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0309 pair_query2067 holo_map017 holo_dim1 holo_nums1 entry_holo1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    46 66 51 37 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query4473 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 46 51 52 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 46 66 4 52 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3463 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 66 46 4 37 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3483 ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_0053 :
    rowColumnCheck integerGrams directData pair0310 53 = true :=
  row_decoded_column integerGrams directData pair0310 pair0053 53 pair_query0053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0053 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair0053 4 52 0 53 0 0 0 0 0 pair_query0310.permutations pair_query0053.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair0053 310 53 81 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0053 holo_map081 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    53 52 4 1 10 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0438 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 53 0 52 85 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 0 53 4 85 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3484 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 0 4 4 1 28 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_0310 :
    rowColumnCheck integerGrams directData pair0310 310 = true :=
  row_decoded_column integerGrams directData pair0310 pair0310 310 pair_query0310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0310 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0310 pair0310 4 52 4 52 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0310.permutations
    pair_query0310.permutations (row_hnum_of_cached_queries integerGrams directData pair0310 pair0310 310 310 81 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0310
    pair_query0310 holo_map081 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 52 52 0 0 4 52 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 52 4 52 81 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0320 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 52 4 81 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3488 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    52 4 4 0 0 52 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3536 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3488 (by decide +kernel) )) scalar047_03)

theorem coefficient_0310_0551 :
    rowColumnCheck integerGrams directData pair0310 551 = true :=
  row_decoded_column integerGrams directData pair0310 pair0551 551 pair_query0551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0551 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0310 pair0551 4 52 8 51 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0310.permutations
    pair_query0551.permutations (row_hnum_of_cached_queries integerGrams directData pair0310 pair0551 310 551 81 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0310 pair_query0551 holo_map081 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 51 52 64 1 30 38 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 8 52 17 1 4 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0319 ordered_query0588 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 51 4 17 1 15 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3492 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 51 8 4 64 1 28 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3535 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1140 (by decide +kernel) )) scalar030_02)

theorem coefficient_0310_0773 :
    rowColumnCheck integerGrams directData pair0310 773 = true :=
  row_decoded_column integerGrams directData pair0310 pair0773 773 pair_query0773.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0773 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair0773 4 52 12 47 0 0 0 0 0 pair_query0310.permutations pair_query0773.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair0773 310 773 81 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0773 holo_map081 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12
    47 52 68 1 20 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0808 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 47 12 52 21 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0315 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 47 4 21 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 12 4 68 1 18 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0750 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_0828 :
    rowColumnCheck integerGrams directData pair0310 828 = true :=
  row_decoded_column integerGrams directData pair0310 pair0828 828 pair_query0828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0828 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair0828 4 52 13 48 0 0 0 0 0 pair_query0310.permutations pair_query0828.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair0828 310 828 81 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0828 holo_map081 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13
    48 52 76 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 48 13 52 29 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 48 4 29 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3497 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 13 4 76 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_0882 :
    rowColumnCheck integerGrams directData pair0310 882 = true :=
  row_decoded_column integerGrams directData pair0310 pair0882 882 pair_query0882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0882 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair0882 4 52 14 49 0 0 0 0 0 pair_query0310.permutations pair_query0882.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair0882 310 882 81 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0882 holo_map081 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14
    49 52 204 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 49 14 52 157 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 49 4 157 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3498 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 14 4 204 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0942
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_0935 :
    rowColumnCheck integerGrams directData pair0310 935 = true :=
  row_decoded_column integerGrams directData pair0310 pair0935 935 pair_query0935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0935 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair0935 4 52 15 50 0 0 0 0 0 pair_query0310.permutations pair_query0935.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair0935 310 935 81 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0935 holo_map081 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15
    50 52 196 2 20 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 50 15 52 149 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 50 4 149 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3499 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 15 4 196 2 15 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3534 ordered_query1009
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0445 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_1275 :
    rowColumnCheck integerGrams directData pair0310 1275 = true :=
  row_decoded_column integerGrams directData pair0310 pair1275 1275 pair_query1275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1275 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair1275 4 52 22 54 0 0 0 0 0 pair_query0310.permutations pair_query1275.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair1275 310 1275 81 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1275 holo_map081 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    22 54 52 70 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 54 22 52 23 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 54 4 23 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3506 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 22 4 70 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3538 ordered_query1478 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_1563 :
    rowColumnCheck integerGrams directData pair0310 1563 = true :=
  row_decoded_column integerGrams directData pair0310 pair1563 1563 pair_query1563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1563 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair1563 4 52 29 55 0 0 0 0 0 pair_query0310.permutations pair_query1563.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair1563 310 1563 81 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1563 holo_map081 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    29 55 52 102 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 29 52 55 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 55 4 55 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3513 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 29 4 102 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3539 ordered_query1947 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_1802 :
    rowColumnCheck integerGrams directData pair0310 1802 = true :=
  row_decoded_column integerGrams directData pair0310 pair1802 1802 pair_query1802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1802 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair1802 4 52 36 56 0 0 0 0 0 pair_query0310.permutations pair_query1802.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair1802 310 1802 81 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1802 holo_map081 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    36 56 52 100 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 56 36 52 53 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 36 56 4 53 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3520 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 56 36 4 100 2 6 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3540 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_1839 :
    rowColumnCheck integerGrams directData pair0310 1839 = true :=
  row_decoded_column integerGrams directData pair0310 pair1839 1839 pair_query1839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1839 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0310 pair1839 4 52 37 63 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0310.permutations
    pair_query1839.permutations (row_hnum_of_cached_queries integerGrams directData pair0310 pair1839 310 1839 81 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0310
    pair_query1839 holo_map081 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 63 52 5 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0305 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    63 37 52 84 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0331 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 63 4 84 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3521 ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 63 37 4 5 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3547 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0310_1948 :
    rowColumnCheck integerGrams directData pair0310 1948 = true :=
  row_decoded_column integerGrams directData pair0310 pair1948 1948 pair_query1948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1948 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair1948 4 52 41 62 0 0 0 0 0 pair_query0310.permutations pair_query1948.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair1948 310 1948 81 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1948 holo_map081 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 62 52 1 1 4 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0195 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 41 52 80 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 62 4 80 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3525 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 41 4 1 1 25 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3546 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1014 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_1972 :
    rowColumnCheck integerGrams directData pair0310 1972 = true :=
  row_decoded_column integerGrams directData pair0310 pair1972 1972 pair_query1972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1972 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310 pair1972 4 52 42 61 0 0 0 0 0 pair_query0310.permutations pair_query1972.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0310 pair1972 310 1972 81 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1972 holo_map081 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    42 61 52 65 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 42 52 16 1 4 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 61 4 16 1 25 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61 42 4 65 2 22 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3545 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0310_1992 :
    rowColumnCheck integerGrams directData pair0310 1992 = true :=
  row_decoded_column integerGrams directData pair0310 pair1992 1992 pair_query1992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1992 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0310
    pair1992 4 52 43 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0310.permutations pair_query1992.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0310 pair1992 310 1992 81 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1992
    holo_map081 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 43 57 52 69 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0311 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    57 43 52 20 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0325 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 57 4 20 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query3527 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 57 43 4 69 2 21 19 28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3541 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_01)

theorem coefficient_0311_0052 :
    rowColumnCheck integerGrams directData pair0311 52 = true :=
  row_decoded_column integerGrams directData pair0311 pair0052 52 pair_query0052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0052 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair0052 4 53 0 52 0 0 0 0 0 pair_query0311.permutations pair_query0052.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair0052 311 52 85 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0052 holo_map085 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    52 53 4 1 10 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0428 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 52 0 53 81 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 0 52 4 81 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3551 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 0 4 4 1 38 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1520 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_0311 :
    rowColumnCheck integerGrams directData pair0311 311 = true :=
  row_decoded_column integerGrams directData pair0311 pair0311 311 pair_query0311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0311 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0311 pair0311 4 53 4 53 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0311.permutations
    pair_query0311.permutations (row_hnum_of_cached_queries integerGrams directData pair0311 pair0311 311 311 85 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0311
    pair_query0311 holo_map085 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 53 53 0 0 4 53 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 53 4 53 85 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0321 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 53 4 85 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3555 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    53 4 4 0 0 53 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3604 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3555 (by decide +kernel) )) scalar047_03)

theorem coefficient_0311_0547 :
    rowColumnCheck integerGrams directData pair0311 547 = true :=
  row_decoded_column integerGrams directData pair0311 pair0547 547 pair_query0547.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0547 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair0547 4 53 8 47 0 0 0 0 0 pair_query0311.permutations pair_query0547.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair0547 311 547 85 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0547 holo_map085 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8
    47 53 64 1 30 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1208 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 47 8 53 21 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0315 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 47 4 21 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 8 4 64 1 18 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0740 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_0606 :
    rowColumnCheck integerGrams directData pair0311 606 = true :=
  row_decoded_column integerGrams directData pair0311 pair0606 606 pair_query0606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0606 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair0606 4 53 9 48 0 0 0 0 0 pair_query0311.permutations pair_query0606.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair0606 311 606 85 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0606 holo_map085 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9
    48 53 72 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 48 9 53 29 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 48 4 29 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3560 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 9 4 72 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_0664 :
    rowColumnCheck integerGrams directData pair0311 664 = true :=
  row_decoded_column integerGrams directData pair0311 pair0664 664 pair_query0664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0664 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair0664 4 53 10 49 0 0 0 0 0 pair_query0311.permutations pair_query0664.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair0664 311 664 85 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0664 holo_map085 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10
    49 53 200 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 49 10 53 157 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 49 4 157 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3561 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 10 4 200 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0674
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_0721 :
    rowColumnCheck integerGrams directData pair0311 721 = true :=
  row_decoded_column integerGrams directData pair0311 pair0721 721 pair_query0721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0721 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair0721 4 53 11 50 0 0 0 0 0 pair_query0311.permutations pair_query0721.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair0721 311 721 85 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0721 holo_map085 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11
    50 53 192 2 24 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 50 11 53 149 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 50 4 149 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3562 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 11 4 192 2 15 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0741
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_0777 :
    rowColumnCheck integerGrams directData pair0311 777 = true :=
  row_decoded_column integerGrams directData pair0311 pair0777 777 pair_query0777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0777 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0311 pair0777 4 53 12 51 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0311.permutations
    pair_query0777.permutations (row_hnum_of_cached_queries integerGrams directData pair0311 pair0777 311 777 85 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0311 pair_query0777 holo_map085 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 51 53 68 1 20 28 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0828 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 12 53 17 1 4 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0319 ordered_query0857 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12 51 4 17 1 16 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3563 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0654 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 51 12 4 68 1 38 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3602 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1550 (by decide +kernel) )) scalar030_02)

theorem coefficient_0311_1230 :
    rowColumnCheck integerGrams directData pair0311 1230 = true :=
  row_decoded_column integerGrams directData pair0311 pair1230 1230 pair_query1230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair1230 4 53 21 54 0 0 0 0 0 pair_query0311.permutations pair_query1230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair1230 311 1230 85 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1230 holo_map085 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    21 54 53 66 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 54 21 53 23 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query1460 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 21 54 4 23 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3572 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 54 21 4 66 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3605 ordered_query1411 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_1525 :
    rowColumnCheck integerGrams directData pair0311 1525 = true :=
  row_decoded_column integerGrams directData pair0311 pair1525 1525 pair_query1525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1525 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair1525 4 53 28 55 0 0 0 0 0 pair_query0311.permutations pair_query1525.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair1525 311 1525 85 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1525 holo_map085 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    28 55 53 98 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 28 53 55 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query1929 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 28 55 4 55 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3579 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 28 4 98 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3606 ordered_query1880 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_1771 :
    rowColumnCheck integerGrams directData pair0311 1771 = true :=
  row_decoded_column integerGrams directData pair0311 pair1771 1771 pair_query1771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1771 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair1771 4 53 35 56 0 0 0 0 0 pair_query0311.permutations pair_query1771.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair1771 311 1771 85 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1771 holo_map085 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    35 56 53 96 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query3805 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 35 53 53 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query2398 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 35 56 4 53 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3586 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 56 35 4 96 2 6 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3607 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_1838 :
    rowColumnCheck integerGrams directData pair0311 1838 = true :=
  row_decoded_column integerGrams directData pair0311 pair1838 1838 pair_query1838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1838 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311
    pair1838 4 53 37 62 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0311.permutations pair_query1838.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0311 pair1838 311 1838 85 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1838
    holo_map085 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 62 53 5 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0305 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 62 37 53 80 2 9 24 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0330 ordered_query2532 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 62 4 80 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3588
    ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 37 4 5 2 23 10 28
    1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3613 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0311_1949 :
    rowColumnCheck integerGrams directData pair0311 1949 = true :=
  row_decoded_column integerGrams directData pair0311 pair1949 1949 pair_query1949.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1949 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair1949 4 53 41 63 0 0 0 0 0 pair_query0311.permutations pair_query1949.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair1949 311 1949 85 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1949 holo_map085 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 63 53 1 1 4 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0196 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 41 53 84 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 63 4 84 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3592 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63 41 4 1 1 26 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3614 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1054 (by decide +kernel) )) scalar065_10)

theorem coefficient_0311_1968 :
    rowColumnCheck integerGrams directData pair0311 1968 = true :=
  row_decoded_column integerGrams directData pair0311 pair1968 1968 pair_query1968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1968 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0311 pair1968 4 53 42 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0311.permutations
    pair_query1968.permutations (row_hnum_of_cached_queries integerGrams directData pair0311 pair1968 311 1968 85 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0311
    pair_query1968 holo_map085 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 42 57 53 65 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0310 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    57 42 53 20 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0325 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42 57 4 20 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3593 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 57 42 4 65 2 21 18 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3608 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0311_1996 :
    rowColumnCheck integerGrams directData pair0311 1996 = true :=
  row_decoded_column integerGrams directData pair0311 pair1996 1996 pair_query1996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1996 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0311 pair1996 4 53 43 61 0 0 0 0 0 pair_query0311.permutations pair_query1996.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0311 pair1996 311 1996 85 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1996 holo_map085 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    43 61 53 69 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 43 53 16 1 4 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0329 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 43 61 4 16 1 26 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query4091
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 61 43 4 69 2 23 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3612 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0312_0312 :
    rowColumnCheck integerGrams directData pair0312 312 = true :=
  row_decoded_column integerGrams directData pair0312 pair0312 312 pair_query0312.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair0312 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0312 pair0312 4 54 4 54 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0312.permutations
    pair_query0312.permutations (row_hnum_of_cached_queries integerGrams directData pair0312 pair0312 312 312 23 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0312
    pair_query0312 holo_map023 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 54 54 0 0 4 54 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0322 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 54 4 54 23 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0322 ordered_query0322 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 4 54 4 23 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3622 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    54 4 4 0 0 54 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3672 ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3622 (by decide +kernel) )) scalar030_06)

theorem coefficient_0312_0987 :
    rowColumnCheck integerGrams directData pair0312 987 = true :=
  row_decoded_column integerGrams directData pair0312 pair0987 987 pair_query0987.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair0987 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0312
    pair0987 4 54 16 51 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0312.permutations pair_query0987.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0312 pair0987 312 987 23 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0312 pair_query0987 holo_map023
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 51 54 6 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 51 16 54 17 1 4 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0319 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 16 51 4 17 1 17 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3634
    ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 16 4 6 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3669 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0312_1177 :
    rowColumnCheck integerGrams directData pair0312 1177 = true :=
  row_decoded_column integerGrams directData pair0312 pair1177 1177 pair_query1177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1177 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0312
    pair1177 4 54 20 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0312.permutations pair_query1177.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0312 pair1177 312 1177 23 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1177 holo_map023
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 47 54 2 1 4 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0288 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 47
    20 54 21 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0315 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 47 4 21 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3638
    ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 47 20 4 2 1 18 14 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3665 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0734 (by decide +kernel) )) scalar030_03)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
