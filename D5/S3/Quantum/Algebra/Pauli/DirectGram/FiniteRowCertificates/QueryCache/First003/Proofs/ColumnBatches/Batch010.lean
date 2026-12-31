/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch010.coefficient_0248_0932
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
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

theorem coefficient_0248_0932 :
    rowColumnCheck integerGrams directData pair0248 932 = true :=
  row_decoded_column integerGrams directData pair0248 pair0932 932 pair_query0932.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0932 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0248
    pair0932 3 53 15 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0248.permutations pair_query0932.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0248 pair0932 248 932 209 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0932 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 47 53 64 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0216 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 15 53 145 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0248 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 15 47 3 145 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3566 ordered_query3152 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 15 3 64 1 18 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3598 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0248_1923 :
    rowColumnCheck integerGrams directData pair0248 1923 = true :=
  row_decoded_column integerGrams directData pair0248 pair1923 1923 pair_query1923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair1923 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0248 pair1923 3 53 40 63 0 0 0 0 0 pair_query0248.permutations pair_query1923.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0248 pair1923 248 1923 209 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0248 pair_query1923 holo_map209 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 63 53 1 1 3 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 40 53 208 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query2733 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 40 63 3 208 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3591 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63 40 3 1 1 26 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3614 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) )) scalar065_10)

theorem coefficient_0248_1995 :
    rowColumnCheck integerGrams directData pair0248 1995 = true :=
  row_decoded_column integerGrams directData pair0248 pair1995 1995 pair_query1995.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair1995 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0248 pair1995 3 53 43 60 0 0 0 0 0 pair_query0248.permutations pair_query1995.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0248 pair1995 248 1995 209 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0248 pair_query1995 holo_map209 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    43 60 53 193 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query4073 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 43 53 16 1 3 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 43 60 3 16 1 26 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 60 43 3 193 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3611 ordered_query2884 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0249_0249 :
    rowColumnCheck integerGrams directData pair0249 249 = true :=
  row_decoded_column integerGrams directData pair0249 pair0249 249 pair_query0249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair0249 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0249 pair0249 3 54 3 54 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0249.permutations
    pair_query0249.permutations (row_hnum_of_cached_queries integerGrams directData pair0249 pair0249 249 249 147 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0249
    pair_query0249 holo_map147 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 54 54 0 0 3 54 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0255 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 54 3 54 147 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0255 ordered_query0255 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 3 54 3 147 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3621 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    54 3 3 0 0 54 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3672 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3621 (by decide +kernel) )) scalar030_06)

theorem coefficient_0249_0986 :
    rowColumnCheck integerGrams directData pair0249 986 = true :=
  row_decoded_column integerGrams directData pair0249 pair0986 986 pair_query0986.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair0986 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0249
    pair0986 3 54 16 50 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0249.permutations pair_query0986.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0249 pair0986 249 986 147 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0249 pair_query0986 holo_map147
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 50 54 130 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query3404 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 16 54 17 1 3 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0251 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 16 50 3 17 1 17 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3634
    ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0693 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 50 16 3 130 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3668 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0249_1035 :
    rowColumnCheck integerGrams directData pair0249 1035 = true :=
  row_decoded_column integerGrams directData pair0249 pair1035 1035 pair_query1035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1035 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0249 pair1035 3 54 17 49 0 0 0 0 0 pair_query0249.permutations pair_query1035.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0249 pair1035 249 1035 147 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1035 holo_map147 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    17 49 54 138 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query3337 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 17 54 25 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 49 3 25 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3635 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 49 17 3 138 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3667 ordered_query1142
    mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0249_1083 :
    rowColumnCheck integerGrams directData pair0249 1083 = true :=
  row_decoded_column integerGrams directData pair0249 pair1083 1083 pair_query1083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0249 pair1083 3 54 18 48 0 0 0 0 0 pair_query0249.permutations pair_query1083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0249 pair1083 249 1083 147 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1083 holo_map147 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 48 54 10 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 48 18 54 153 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 48 3 153 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3636 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 18 3 10 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3666 ordered_query1209 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0249_1130 :
    rowColumnCheck integerGrams directData pair0249 1130 = true :=
  row_decoded_column integerGrams directData pair0249 pair1130 1130 pair_query1130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1130 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0249
    pair1130 3 54 19 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0249.permutations pair_query1130.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0249 pair1130 249 1130 147 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1130 holo_map147
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 47 54 2 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0220 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47
    19 54 145 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0248 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 47 3 145 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3637
    ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 47 19 3 2 1 18 13 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3665 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0249_1447 :
    rowColumnCheck integerGrams directData pair0249 1447 = true :=
  row_decoded_column integerGrams directData pair0249 pair1447 1447 pair_query1447.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1447 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0249 pair1447 3 54 26 56 0 0 0 0 0 pair_query0249.permutations pair_query1447.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0249 pair1447 249 1447 147 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1447 holo_map147 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26
    56 54 34 1 3 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 26 54 177 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query1796 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 26 56 3 177 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3644 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 56 26 3 34 1 28 13 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3674 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0249_1705 :
    rowColumnCheck integerGrams directData pair0249 1705 = true :=
  row_decoded_column integerGrams directData pair0249 pair1705 1705 pair_query1705.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1705 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0249 pair1705 3 54 33 55 0 0 0 0 0 pair_query0249.permutations pair_query1705.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0249 pair1705 249 1705 147 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1705 holo_map147 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33
    55 54 32 1 3 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 33 54 179 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query2265 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 33 55 3 179 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3651 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 33 3 32 1 38 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3673 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0249_1924 :
    rowColumnCheck integerGrams directData pair0249 1924 = true :=
  row_decoded_column integerGrams directData pair0249 pair1924 1924 pair_query1924.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair1924 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0249 pair1924 3 54 40 64 0 0 0 0 0 pair_query0249.permutations pair_query1924.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0249 pair1924 249 1924 147 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0249 pair_query1924 holo_map147 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 64 54 1 1 3 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 40 54 146 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query2734 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 40 64 3 146 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3658 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 64 40 3 1 1 27 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3682 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) )) scalar065_10)

theorem coefficient_0249_2018 :
    rowColumnCheck integerGrams directData pair0249 2018 = true :=
  row_decoded_column integerGrams directData pair0249 pair2018 2018 pair_query2018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0249 pair2018 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0249 pair2018 3 54 44 60 0 0 0 0 0 pair_query0249.permutations pair_query2018.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0249 pair2018 249 2018 147 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0249 pair_query2018 holo_map147 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    44 60 54 131 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query4074 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 44 54 16 1 3 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 60 3 16 1 27 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3662 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 60 44 3 131 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3678 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0250_0250 :
    rowColumnCheck integerGrams directData pair0250 250 = true :=
  row_decoded_column integerGrams directData pair0250 pair0250 250 pair_query0250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair0250 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0250 pair0250 3 55 3 55 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0250.permutations
    pair_query0250.permutations (row_hnum_of_cached_queries integerGrams directData pair0250 pair0250 250 250 179 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0250
    pair_query0250 holo_map179 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 55 55 0 0 3 55 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0256 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 55 3 55 179 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0256 ordered_query0256 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 3 55 3 179 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3688 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    55 3 3 0 0 55 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3740 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3688 (by decide +kernel) )) scalar030_06)

theorem coefficient_0250_1139 :
    rowColumnCheck integerGrams directData pair0250 1139 = true :=
  row_decoded_column integerGrams directData pair0250 pair1139 1139 pair_query1139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1139 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0250 pair1139 3 55 19 56 0 0 0 0 0 pair_query0250.permutations pair_query1139.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0250 pair1139 250 1139 179 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1139 holo_map179 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 56 55 2 1 3 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 19 55 177 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query1328 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 19 56 3 177 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3704 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 19 3 2 1 28 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3741 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0250_1315 :
    rowColumnCheck integerGrams directData pair0250 1315 = true :=
  row_decoded_column integerGrams directData pair0250 pair1315 1315 pair_query1315.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1315 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0250
    pair1315 3 55 23 50 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0250.permutations pair_query1315.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0250 pair1315 250 1315 179 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1315 holo_map179
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 50 55 162 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query3405 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 23 55 17 1 3 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0251 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 23 50 3 17 1 18 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3708
    ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 50 23 3 162 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3735 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0250_1357 :
    rowColumnCheck integerGrams directData pair0250 1357 = true :=
  row_decoded_column integerGrams directData pair0250 pair1357 1357 pair_query1357.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1357 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0250 pair1357 3 55 24 49 0 0 0 0 0 pair_query0250.permutations pair_query1357.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0250 pair1357 250 1357 179 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1357 holo_map179 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    24 49 55 170 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query3338 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 24 55 25 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 49 3 25 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3709 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 49 24 3 170 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3734 ordered_query1611
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0250_1398 :
    rowColumnCheck integerGrams directData pair0250 1398 = true :=
  row_decoded_column integerGrams directData pair0250 pair1398 1398 pair_query1398.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1398 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0250 pair1398 3 55 25 48 0 0 0 0 0 pair_query0250.permutations pair_query1398.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0250 pair1398 250 1398 179 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1398 holo_map179 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 48 55 42 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query3271 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 48 25 55 153 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 48 3 153 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3710 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 48 25 3 42 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3733 ordered_query1678 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0250_1438 :
    rowColumnCheck integerGrams directData pair0250 1438 = true :=
  row_decoded_column integerGrams directData pair0250 pair1438 1438 pair_query1438.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1438 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0250
    pair1438 3 55 26 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0250.permutations pair_query1438.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0250 pair1438 250 1438 179 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1438 holo_map179
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 47 55 34 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0227 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47
    26 55 145 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0248 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 47 3 145 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3711
    ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 26 3 34 1 18 13 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3732 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0250_1704 :
    rowColumnCheck integerGrams directData pair0250 1704 = true :=
  row_decoded_column integerGrams directData pair0250 pair1704 1704 pair_query1704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1704 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0250 pair1704 3 55 33 54 0 0 0 0 0 pair_query0250.permutations pair_query1704.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0250 pair1704 250 1704 179 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1704 holo_map179 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    33 54 55 32 1 3 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 54 33 55 147 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query2266 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 33 54 3 147 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3718 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 33 3 32 1 28 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3739 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0250_1925 :
    rowColumnCheck integerGrams directData pair0250 1925 = true :=
  row_decoded_column integerGrams directData pair0250 pair1925 1925 pair_query1925.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair1925 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0250 pair1925 3 55 40 65 0 0 0 0 0 pair_query0250.permutations pair_query1925.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0250 pair1925 250 1925 179 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0250 pair_query1925 holo_map179 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 65 55 1 1 3 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 40 55 178 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query2735 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 40 65 3 178 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3725 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 65 40 3 1 1 28 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3750 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0250_2040 :
    rowColumnCheck integerGrams directData pair0250 2040 = true :=
  row_decoded_column integerGrams directData pair0250 pair2040 2040 pair_query2040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0250 pair2040 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0250 pair2040 3 55 45 60 0 0 0 0 0 pair_query0250.permutations pair_query2040.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0250 pair2040 250 2040 179 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0250 pair_query2040 holo_map179 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    45 60 55 163 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query4075 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 45 55 16 1 3 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 60 3 16 1 28 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3730 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 60 45 3 163 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3745 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0251_0251 :
    rowColumnCheck integerGrams directData pair0251 251 = true :=
  row_decoded_column integerGrams directData pair0251 pair0251 251 pair_query0251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair0251 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0251 pair0251 3 56 3 56 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0251.permutations
    pair_query0251.permutations (row_hnum_of_cached_queries integerGrams directData pair0251 pair0251 251 251 177 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0251
    pair_query0251 holo_map177 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 56 56 0 0 3 56 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 56 3 56 177 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0257 ordered_query0257 First066Data.first066_mixed_map177
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 3 56 3 177 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3755 ordered_query3755 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 56 3 3 0 0 56 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3808 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3755 (by decide +kernel) )) scalar030_06)

theorem coefficient_0251_1138 :
    rowColumnCheck integerGrams directData pair0251 1138 = true :=
  row_decoded_column integerGrams directData pair0251 pair1138 1138 pair_query1138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0251 pair1138 3 56 19 55 0 0 0 0 0 pair_query0251.permutations pair_query1138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0251 pair1138 251 1138 177 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1138 holo_map177 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 55 56 2 1 3 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 19 56 179 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query1329 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 19 55 3 179 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3771 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 19 3 2 1 38 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3807 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0251_1445 :
    rowColumnCheck integerGrams directData pair0251 1445 = true :=
  row_decoded_column integerGrams directData pair0251 pair1445 1445 pair_query1445.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1445 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0251 pair1445 3 56 26 54 0 0 0 0 0 pair_query0251.permutations pair_query1445.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0251 pair1445 251 1445 177 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1445 holo_map177 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    26 54 56 34 1 3 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 54 26 56 147 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query1798 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 26 54 3 147 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3778 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 54 26 3 34 1 38 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3806 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0251_1595 :
    rowColumnCheck integerGrams directData pair0251 1595 = true :=
  row_decoded_column integerGrams directData pair0251 pair1595 1595 pair_query1595.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1595 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0251
    pair1595 3 56 30 50 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0251.permutations pair_query1595.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0251 pair1595 251 1595 177 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1595 holo_map177
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 50 56 160 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query3406 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50
    30 56 17 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0251 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 30 50 3 17 1 19 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3782 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 50 30 3 160 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3802 ordered_query2013 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) )) scalar030_04)

theorem coefficient_0251_1630 :
    rowColumnCheck integerGrams directData pair0251 1630 = true :=
  row_decoded_column integerGrams directData pair0251 pair1630 1630 pair_query1630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1630 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0251 pair1630 3 56 31 49 0 0 0 0 0 pair_query0251.permutations pair_query1630.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0251 pair1630 251 1630 177 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1630 holo_map177 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    31 49 56 168 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query3339 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 31 56 25 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 49 3 25 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3783 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 49 31 3 168 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3801 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0251_1664 :
    rowColumnCheck integerGrams directData pair0251 1664 = true :=
  row_decoded_column integerGrams directData pair0251 pair1664 1664 pair_query1664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1664 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0251 pair1664 3 56 32 48 0 0 0 0 0 pair_query0251.permutations pair_query1664.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0251 pair1664 251 1664 177 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1664 holo_map177 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 48 56 40 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query3272 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 48 32 56 153 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 48 3 153 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3784 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 48 32 3 40 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3800 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0251_1697 :
    rowColumnCheck integerGrams directData pair0251 1697 = true :=
  row_decoded_column integerGrams directData pair0251 pair1697 1697 pair_query1697.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1697 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0251
    pair1697 3 56 33 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0251.permutations pair_query1697.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0251 pair1697 251 1697 177 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1697 holo_map177
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 47 56 32 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0234 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47
    33 56 145 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0248 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 47 3 145 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3785
    ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 33 3 32 1 18 13 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3799 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0251_1926 :
    rowColumnCheck integerGrams directData pair0251 1926 = true :=
  row_decoded_column integerGrams directData pair0251 pair1926 1926 pair_query1926.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair1926 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0251 pair1926 3 56 40 66 0 0 0 0 0 pair_query0251.permutations pair_query1926.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0251 pair1926 251 1926 177 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0251 pair_query1926 holo_map177 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 66 56 1 1 3 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 40 56 176 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query2736 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 40 66 3 176 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3792 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 66 40 3 1 1 29 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3818 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) )) scalar065_10)

theorem coefficient_0251_2061 :
    rowColumnCheck integerGrams directData pair0251 2061 = true :=
  row_decoded_column integerGrams directData pair0251 pair2061 2061 pair_query2061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0251 pair2061 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0251 pair2061 3 56 46 60 0 0 0 0 0 pair_query0251.permutations pair_query2061.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0251 pair2061 251 2061 177 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0251 pair_query2061 holo_map177 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    46 60 56 161 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query4076 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 46 56 16 1 3 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 60 3 16 1 29 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3798 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 60 46 3 161 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3812 ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0252_0060 :
    rowColumnCheck integerGrams directData pair0252 60 = true :=
  row_decoded_column integerGrams directData pair0252 pair0060 60 pair_query0060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0060 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0252 pair0060 3 57 0 60 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0252.permutations
    pair_query0060.permutations (row_hnum_of_cached_queries integerGrams directData pair0252 pair0060 252 60 144 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0252
    pair_query0060 holo_map144 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 60 57 128 1 10 19 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    60 0 57 16 1 3 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0261 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 60 3 16 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3819 ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 60 0 3 128 1 9 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3879 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0360 (by decide +kernel) )) scalar030_05)

theorem coefficient_0252_0125 :
    rowColumnCheck integerGrams directData pair0252 125 = true :=
  row_decoded_column integerGrams directData pair0252 pair0125 125 pair_query0125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0125 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0252 pair0125 3 57 1 59 0 0 0 0 0 pair_query0252.permutations pair_query0125.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0252 pair0125 252 125 144 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0125 holo_map144 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1
    59 57 136 1 30 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 1 57 24 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 59 3 24 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3820 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 1 3 136 1 9 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3878 ordered_query0070 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) )) scalar065_10)

theorem coefficient_0252_0189 :
    rowColumnCheck integerGrams directData pair0252 189 = true :=
  row_decoded_column integerGrams directData pair0252 pair0189 189 pair_query0189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0252 pair0189 3 57 2 58 0 0 0 0 0 pair_query0252.permutations pair_query0189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0252 pair0189 252 189 144 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0189 holo_map144 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    58 57 8 1 30 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 58 2 57 152 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 58 3 152 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3821 ordered_query3889 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 2 3 8 1 9 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3877
    ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0380 (by decide +kernel) )) scalar065_10)

theorem coefficient_0252_0252 :
    rowColumnCheck integerGrams directData pair0252 252 = true :=
  row_decoded_column integerGrams directData pair0252 pair0252 252 pair_query0252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0252 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0252
    pair0252 3 57 3 57 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0252.permutations pair_query0252.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0252 pair0252 252 252 144 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0252 pair_query0252 holo_map144 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 57 57 0 0 3 57 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0204
    ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 3 57 144 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0258 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 57 3 144 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3822
    ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 3 3 0 0 57 3 67 1
    1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3876 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3822 (by decide +kernel) )) scalar030_07)

theorem coefficient_0252_0502 :
    rowColumnCheck integerGrams directData pair0252 502 = true :=
  row_decoded_column integerGrams directData pair0252 pair0502 502 pair_query0502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0502 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0252 pair0502 3 57 7 61 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0252.permutations
    pair_query0502.permutations (row_hnum_of_cached_queries integerGrams directData pair0252 pair0502 252 502 144 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0252
    pair_query0502 holo_map144 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 61 57 4 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0208 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    61 7 57 148 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0262 ordered_query0526 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 7 61 3 148 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3826
    ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 7 3 4 1 9 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0252_0733 :
    rowColumnCheck integerGrams directData pair0252 733 = true :=
  row_decoded_column integerGrams directData pair0252 pair0733 733 pair_query0733.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0733 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0252 pair0733 3 57 11 62 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0252.permutations
    pair_query0733.permutations (row_hnum_of_cached_queries integerGrams directData pair0252 pair0733 252 733 144 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0252
    pair_query0733 holo_map144 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 62 57 68 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0212 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    62 11 57 212 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0263 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 11 62 3 212 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3830
    ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 11 3 68 1 9 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3881 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0252_0948 :
    rowColumnCheck integerGrams directData pair0252 948 = true :=
  row_decoded_column integerGrams directData pair0252 pair0948 948 pair_query0948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair0948 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0252 pair0948 3 57 15 63 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0252.permutations
    pair_query0948.permutations (row_hnum_of_cached_queries integerGrams directData pair0252 pair0948 252 948 144 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0252
    pair_query0948 holo_map144 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 63 57 64 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0216 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    63 15 57 208 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0264 ordered_query1062 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 15 63 3 208 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3834
    ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 15 3 64 1 9 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3882 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0252_1147 :
    rowColumnCheck integerGrams directData pair0252 1147 = true :=
  row_decoded_column integerGrams directData pair0252 pair1147 1147 pair_query1147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1147 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0252 pair1147 3 57 19 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0252.permutations
    pair_query1147.permutations (row_hnum_of_cached_queries integerGrams directData pair0252 pair1147 252 1147 144 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0252
    pair_query1147 holo_map144 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 19 64 57 2 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0220 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 64 19 57 146 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0265 ordered_query1330 First066Data.first066_mixed_map146
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 19 64 3 146 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3838 ordered_query4291 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 64 19 3 2 1 9 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3883 ordered_query1276 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373 (by decide +kernel) )) scalar063_03)

theorem coefficient_0252_1456 :
    rowColumnCheck integerGrams directData pair0252 1456 = true :=
  row_decoded_column integerGrams directData pair0252 pair1456 1456 pair_query1456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1456 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0252 pair1456 3 57 26 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0252.permutations
    pair_query1456.permutations (row_hnum_of_cached_queries integerGrams directData pair0252 pair1456 252 1456 144 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0252
    pair_query1456 holo_map144 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 65 57 34 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0227 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 65 26 57 178 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0266 ordered_query1799 First066Data.first066_mixed_map178
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 26 65 3 178 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3845 ordered_query4358 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 65 26 3 34 1 9 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3884 ordered_query1745 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373 (by decide +kernel) )) scalar063_03)

theorem coefficient_0252_1716 :
    rowColumnCheck integerGrams directData pair0252 1716 = true :=
  row_decoded_column integerGrams directData pair0252 pair1716 1716 pair_query1716.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1716 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0252 pair1716 3 57 33 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0252.permutations
    pair_query1716.permutations (row_hnum_of_cached_queries integerGrams directData pair0252 pair1716 252 1716 144 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0252
    pair_query1716 holo_map144 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 66 57 32 1 3 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0234 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0139 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 66 33 57 176 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0267 ordered_query2268 First066Data.first066_mixed_map176
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 33 66 3 176 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3852 ordered_query4425 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 33 3 32 1 9 13 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3885 ordered_query2214 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0373 (by decide +kernel) )) scalar063_03)

theorem coefficient_0252_1826 :
    rowColumnCheck integerGrams directData pair0252 1826 = true :=
  row_decoded_column integerGrams directData pair0252 pair1826 1826 pair_query1826.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1826 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0252 pair1826 3 57 37 50 0 0 0 0 0 pair_query0252.permutations pair_query1826.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0252 pair1826 252 1826 144 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1826 holo_map144 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    37 50 57 129 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0238 ordered_query3407 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 37 57 17 1 3 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 50 3 17 1 30 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3856 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 50 37 3 129 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3869 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0252_1854 :
    rowColumnCheck integerGrams directData pair0252 1854 = true :=
  row_decoded_column integerGrams directData pair0252 pair1854 1854 pair_query1854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1854 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0252 pair1854 3 57 38 49 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0252.permutations
    pair_query1854.permutations (row_hnum_of_cached_queries integerGrams directData pair0252 pair1854 252 1854 144 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0252
    pair_query1854 holo_map144 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38 49 57 137 2 9 21 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0239 ordered_query3340 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 38 57 25 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0250 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 49 3 25 2 24 18 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3857
    ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 49 38 3 137 2 24 18 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3868 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690
    (by decide +kernel) )) scalar056_12)

theorem coefficient_0252_1881 :
    rowColumnCheck integerGrams directData pair0252 1881 = true :=
  row_decoded_column integerGrams directData pair0252 pair1881 1881 pair_query1881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1881 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0252
    pair1881 3 57 39 48 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0252.permutations pair_query1881.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0252 pair1881 252 1881 144 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1881 holo_map144
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 39 48 57 9 2 9 21 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0240 ordered_query3273 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48 39 57 153 2 9 21 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0249 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 48 3 153 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3858 ordered_query3219
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 48 39 3 9 2 24 18 28 1 1 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3867 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) )) scalar056_00)

theorem coefficient_0252_1907 :
    rowColumnCheck integerGrams directData pair0252 1907 = true :=
  row_decoded_column integerGrams directData pair0252 pair1907 1907 pair_query1907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0252 pair1907 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0252 pair1907 3 57 40 47 0 0 0 0 0 pair_query0252.permutations pair_query1907.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0252 pair1907 252 1907 144 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0252 pair_query1907 holo_map144 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 47 57 1 1 3 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 47 40 57 145 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0248 ordered_query2737 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 40 47 3 145 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3859 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 40 3 1 1 30 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3866 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_0059 :
    rowColumnCheck integerGrams directData pair0253 59 = true :=
  row_decoded_column integerGrams directData pair0253 pair0059 59 pair_query0059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0059 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair0059 3 58 0 59 0 0 0 0 0 pair_query0253.permutations pair_query0059.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair0059 253 59 152 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0059 holo_map152 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0
    59 58 128 1 10 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0429 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 0 58 24 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query0058 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 59 3 24 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3886 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 0 3 128 1 39 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3945 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1560 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_0126 :
    rowColumnCheck integerGrams directData pair0253 126 = true :=
  row_decoded_column integerGrams directData pair0253 pair0126 126 pair_query0126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0126 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0253 pair0126 3 58 1 60 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0253.permutations
    pair_query0126.permutations (row_hnum_of_cached_queries integerGrams directData pair0253 pair0126 253 126 152 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0253 pair_query0126 holo_map152 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 60 58 136 1 30 39 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0202 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 1 58 16 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0261 ordered_query0125 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 60 3 16 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3887 ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 60 1 3 136 1 29 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3946 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1180 (by decide +kernel) )) scalar030_02)

theorem coefficient_0253_0188 :
    rowColumnCheck integerGrams directData pair0253 188 = true :=
  row_decoded_column integerGrams directData pair0253 pair0188 188 pair_query0188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair0188 3 58 2 57 0 0 0 0 0 pair_query0253.permutations pair_query0188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair0188 253 188 152 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0188 holo_map152 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    57 58 8 1 30 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1209 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 57 2 58 144 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0258 ordered_query0192 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2 57 3 144 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3888 ordered_query3822 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 2 3 8 1 19 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3943
    ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0780 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_0253 :
    rowColumnCheck integerGrams directData pair0253 253 = true :=
  row_decoded_column integerGrams directData pair0253 pair0253 253 pair_query0253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0253 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0253 pair0253 3 58 3 58 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0253.permutations
    pair_query0253.permutations (row_hnum_of_cached_queries integerGrams directData pair0253 pair0253 253 253 152 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0253
    pair_query0253 holo_map152 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 58 58 0 0 3 58 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 58 3 58 152 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0259 ordered_query0259 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3 58 3 152 2 18 18 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3889 ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 58 3 3 0 0 58 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3944 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3889 (by decide +kernel) )) scalar047_03)

theorem coefficient_0253_0442 :
    rowColumnCheck integerGrams directData pair0253 442 = true :=
  row_decoded_column integerGrams directData pair0253 pair0442 442 pair_query0442.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0442 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair0442 3 58 6 61 0 0 0 0 0 pair_query0253.permutations pair_query0442.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair0442 253 442 152 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0442 holo_map152 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    61 58 12 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 61 6 58 148 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0003
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 61 3 148 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3892 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 6 3 12 2 7 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3947 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_0677 :
    rowColumnCheck integerGrams directData pair0253 677 = true :=
  row_decoded_column integerGrams directData pair0253 pair0677 677 pair_query0677.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0677 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair0677 3 58 10 62 0 0 0 0 0 pair_query0253.permutations pair_query0677.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair0677 253 677 152 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0677 holo_map152 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 62 58 76 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 10 58 212 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query0728 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 62 3 212 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3896 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 10 3 76 2 7 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3948 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_0896 :
    rowColumnCheck integerGrams directData pair0253 896 = true :=
  row_decoded_column integerGrams directData pair0253 pair0896 896 pair_query0896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair0896 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair0896 3 58 14 63 0 0 0 0 0 pair_query0253.permutations pair_query0896.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair0896 253 896 152 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query0896 holo_map152 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    14 63 58 72 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 14 58 208 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query0996 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 14 63 3 208 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3900 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 14 3 72 2 7 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3949 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_1099 :
    rowColumnCheck integerGrams directData pair0253 1099 = true :=
  row_decoded_column integerGrams directData pair0253 pair1099 1099 pair_query1099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair1099 3 58 18 64 0 0 0 0 0 pair_query0253.permutations pair_query1099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair1099 253 1099 152 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1099 holo_map152 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 64 58 10 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 18 58 146 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query1264 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 18 64 3 146 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3904 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 18 3 10 2 7 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3950 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_1415 :
    rowColumnCheck integerGrams directData pair0253 1415 = true :=
  row_decoded_column integerGrams directData pair0253 pair1415 1415 pair_query1415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1415 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair1415 3 58 25 65 0 0 0 0 0 pair_query0253.permutations pair_query1415.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair1415 253 1415 152 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1415 holo_map152 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 65 58 42 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query4413 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 25 58 178 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query1733 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 25 65 3 178 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3911 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 65 25 3 42 2 7 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3951 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_1682 :
    rowColumnCheck integerGrams directData pair0253 1682 = true :=
  row_decoded_column integerGrams directData pair0253 pair1682 1682 pair_query1682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1682 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair1682 3 58 32 66 0 0 0 0 0 pair_query0253.permutations pair_query1682.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair1682 253 1682 152 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1682 holo_map152 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 66 58 40 2 9 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query4480 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 32 58 176 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query2202 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 32 66 3 176 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3918 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 66 32 3 40 2 7 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3952 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_1825 :
    rowColumnCheck integerGrams directData pair0253 1825 = true :=
  row_decoded_column integerGrams directData pair0253 pair1825 1825 pair_query1825.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1825 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253
    pair1825 3 58 37 49 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0253.permutations pair_query1825.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0253 pair1825 253 1825 152 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1825
    holo_map152 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 49 58 129 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0238 ordered_query3341 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 37 58 25 2 9 20 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0250 ordered_query2537 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 37 49 3 25 2 25 18 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3923
    ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 49 37 3 129 2 27 10 28 (-1) 1
    (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3935 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0253_1855 :
    rowColumnCheck integerGrams directData pair0253 1855 = true :=
  row_decoded_column integerGrams directData pair0253 pair1855 1855 pair_query1855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1855 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair1855 3 58 38 50 0 0 0 0 0 pair_query0253.permutations pair_query1855.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair1855 253 1855 152 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1855 holo_map152 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    38 50 58 137 2 9 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query3408 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 38 58 17 1 3 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query2604 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 38 50 3 17 1 31 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3924 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 50 38 3 137 2 26 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3936 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_0253_1880 :
    rowColumnCheck integerGrams directData pair0253 1880 = true :=
  row_decoded_column integerGrams directData pair0253 pair1880 1880 pair_query1880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1880 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0253 pair1880 3 58 39 47 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0253.permutations
    pair_query1880.permutations (row_hnum_of_cached_queries integerGrams directData pair0253 pair1880 253 1880 152 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0253
    pair_query1880 holo_map152 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 39 47 58 9 2 9 20 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0240 ordered_query3207 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    47 39 58 145 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0248 ordered_query2671 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 39 47 3 145 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3925
    ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 47 39 3 9 2 25 18 28 1 1
    (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3933 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0253_1908 :
    rowColumnCheck integerGrams directData pair0253 1908 = true :=
  row_decoded_column integerGrams directData pair0253 pair1908 1908 pair_query1908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0253 pair1908 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0253 pair1908 3 58 40 48 0 0 0 0 0 pair_query0253.permutations pair_query1908.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0253 pair1908 253 1908 152 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0253 pair_query1908 holo_map152 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 48 58 1 1 3 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0141 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 48 40 58 153 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 40 48 3 153 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3926 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 48 40 3 1 1 31 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3934 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1253 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_0058 :
    rowColumnCheck integerGrams directData pair0254 58 = true :=
  row_decoded_column integerGrams directData pair0254 pair0058 58 pair_query0058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair0058 3 59 0 58 0 0 0 0 0 pair_query0254.permutations pair_query0058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair0058 254 58 24 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0058 holo_map024 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 58
    59 128 1 10 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0439 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 58 0 59 152 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query0059 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 0 58 3 152 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3953 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 0 3 128 1 29 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4011 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_0123 :
    rowColumnCheck integerGrams directData pair0254 123 = true :=
  row_decoded_column integerGrams directData pair0254 pair0123 123 pair_query0123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0123 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair0123 3 59 1 57 0 0 0 0 0 pair_query0254.permutations pair_query0123.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair0123 254 123 24 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0123 holo_map024 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 57
    59 136 1 30 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 57 1 59 144 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0258 ordered_query0126 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 1 57 3 144 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3954 ordered_query3822
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 1 3 136 1 19 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4010 ordered_query0070 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0780 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_0191 :
    rowColumnCheck integerGrams directData pair0254 191 = true :=
  row_decoded_column integerGrams directData pair0254 pair0191 191 pair_query0191.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0191 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0254 pair0191 3 59 2 60 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0254.permutations
    pair_query0191.permutations (row_hnum_of_cached_queries integerGrams directData pair0254 pair0191 254 191 24 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0254
    pair_query0191 holo_map024 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 60 59 8 1 30 39 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1239 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    60 2 59 16 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0261 ordered_query0193 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 2 60 3 16 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query3955 ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 60 2 3 8 1 29 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4013 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1180 (by decide +kernel) )) scalar030_02)

theorem coefficient_0254_0254 :
    rowColumnCheck integerGrams directData pair0254 254 = true :=
  row_decoded_column integerGrams directData pair0254 pair0254 254 pair_query0254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0254 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0254 pair0254 3 59 3 59 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0254.permutations
    pair_query0254.permutations (row_hnum_of_cached_queries integerGrams directData pair0254 pair0254 254 254 24 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0254
    pair_query0254 holo_map024 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 59 59 0 0 3 59 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0260 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 59 3 59 24 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0260 ordered_query0260 First066Data.first066_mixed_map024
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 3 59 3 24 2 18 18 28 1 1 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3956 ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 59 59 3 3 0 0 59 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4012 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3956 (by decide +kernel) )) scalar047_03)

theorem coefficient_0254_0381 :
    rowColumnCheck integerGrams directData pair0254 381 = true :=
  row_decoded_column integerGrams directData pair0254 pair0381 381 pair_query0381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0381 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair0381 3 59 5 61 0 0 0 0 0 pair_query0254.permutations pair_query0381.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair0381 254 381 24 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0381 holo_map024 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 61
    59 140 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 5 59 148 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query0394 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 5 61 3 148 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3958 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 5 3 140 2 7 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4014 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_0620 :
    rowColumnCheck integerGrams directData pair0254 620 = true :=
  row_decoded_column integerGrams directData pair0254 pair0620 620 pair_query0620.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0620 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair0620 3 59 9 62 0 0 0 0 0 pair_query0254.permutations pair_query0620.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair0620 254 620 24 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0620 holo_map024 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 62
    59 204 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 9 59 212 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query0662 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 9 62 3 212 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3962 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 9 3 204 2 7 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4015 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_0843 :
    rowColumnCheck integerGrams directData pair0254 843 = true :=
  row_decoded_column integerGrams directData pair0254 pair0843 843 pair_query0843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair0843 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair0843 3 59 13 63 0 0 0 0 0 pair_query0254.permutations pair_query0843.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair0843 254 843 24 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query0843 holo_map024 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13 63
    59 200 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 13 59 208 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query0930 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 13 63 3 208 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3966 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 13 3 200 2 7 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4016 ordered_query0874 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_1050 :
    rowColumnCheck integerGrams directData pair0254 1050 = true :=
  row_decoded_column integerGrams directData pair0254 pair1050 1050 pair_query1050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1050 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair1050 3 59 17 64 0 0 0 0 0 pair_query0254.permutations pair_query1050.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair1050 254 1050 24 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1050 holo_map024 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17
    64 59 138 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 17 59 146 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query1198 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 17 64 3 146 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3970 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 17 3 138 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4017 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_1373 :
    rowColumnCheck integerGrams directData pair0254 1373 = true :=
  row_decoded_column integerGrams directData pair0254 pair1373 1373 pair_query1373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1373 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair1373 3 59 24 65 0 0 0 0 0 pair_query0254.permutations pair_query1373.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair1373 254 1373 24 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1373 holo_map024 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24
    65 59 170 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query4414 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 24 59 178 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query1667 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 24 65 3 178 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3977 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 65 24 3 170 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4018 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_1647 :
    rowColumnCheck integerGrams directData pair0254 1647 = true :=
  row_decoded_column integerGrams directData pair0254 pair1647 1647 pair_query1647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1647 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair1647 3 59 31 66 0 0 0 0 0 pair_query0254.permutations pair_query1647.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair1647 254 1647 24 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1647 holo_map024 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31
    66 59 168 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query4481 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 31 59 176 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query2136 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 31 66 3 176 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3984 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 66 31 3 168 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4019 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0254_1824 :
    rowColumnCheck integerGrams directData pair0254 1824 = true :=
  row_decoded_column integerGrams directData pair0254 pair1824 1824 pair_query1824.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1824 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0254 pair1824 3 59 37 48 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0254.permutations
    pair_query1824.permutations (row_hnum_of_cached_queries integerGrams directData pair0254 pair1824 254 1824 24 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0254
    pair_query1824 holo_map024 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 48 59 129 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0238 ordered_query3275 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    48 37 59 153 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0249 ordered_query2538 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 37 48 3 153 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3990 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    48 37 3 129 2 26 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4001 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0738 (by decide +kernel) )) scalar047_00)

theorem coefficient_0254_1852 :
    rowColumnCheck integerGrams directData pair0254 1852 = true :=
  row_decoded_column integerGrams directData pair0254 pair1852 1852 pair_query1852.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1852 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254
    pair1852 3 59 38 47 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0254.permutations pair_query1852.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0254 pair1852 254 1852 24 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1852 holo_map024
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38 47 59 137 2 9 20 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0239 ordered_query3208 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 38 59 145 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0248 ordered_query2605 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 38 47 3 145 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3991 ordered_query3152 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 47 38 3 137 2 25 18 28 1 (-1) (-34242231940427512342629963675)
    34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4000 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) )) scalar030_01)

theorem coefficient_0254_1883 :
    rowColumnCheck integerGrams directData pair0254 1883 = true :=
  row_decoded_column integerGrams directData pair0254 pair1883 1883 pair_query1883.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0254 pair1883 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0254 pair1883 3 59 39 50 0 0 0 0 0 pair_query0254.permutations pair_query1883.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0254 pair1883 254 1883 24 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0254 pair_query1883 holo_map024 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 50 59 9 2 9 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query3409 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 39 59 17 1 3 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query2672 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 39 50 3 17 1 32 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3992 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 50 39 3 9 2 26 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4003 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
