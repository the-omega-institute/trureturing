/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch012.coefficient_0195_1046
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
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

theorem coefficient_0195_1046 :
    rowColumnCheck integerGrams directData pair0195 1046 = true :=
  row_decoded_column integerGrams directData pair0195 pair1046 1046 pair_query1046.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1046 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0195 pair1046 2 64 17 60 0 0 0 0 0 pair_query0195.permutations pair_query1046.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0195 pair1046 195 1046 154 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1046 holo_map154 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    17 60 64 130 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 17 64 24 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query1203 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 17 60 2 24 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4305 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 17 2 130 2 16 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4348 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0195_1092 :
    rowColumnCheck integerGrams directData pair0195 1092 = true :=
  row_decoded_column integerGrams directData pair0195 pair1092 1092 pair_query1092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1092 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0195
    pair1092 2 64 18 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0195.permutations pair_query1092.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0195 pair1092 195 1092 154 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1092 holo_map154
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 57 64 2 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0152 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57
    18 64 152 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0191 ordered_query1270 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18 57 2 152 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510
    IntegerQuarticData.mixed2 ordered_query4306 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 57 18 2 2 1 19 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4345 ordered_query1208 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772 (by decide +kernel) )) scalar030_03)

theorem coefficient_0195_1141 :
    rowColumnCheck integerGrams directData pair0195 1141 = true :=
  row_decoded_column integerGrams directData pair0195 pair1141 1141 pair_query1141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1141 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0195 pair1141 2 64 19 58 0 0 0 0 0 pair_query0195.permutations pair_query1141.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0195 pair1141 195 1141 154 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1141 holo_map154 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 58 64 10 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 58 19 64 144 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query1337 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19 58 2 144 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4307 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 19 2 10 2 16 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4346 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0195_1416 :
    rowColumnCheck integerGrams directData pair0195 1416 = true :=
  row_decoded_column integerGrams directData pair0195 pair1416 1416 pair_query1416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1416 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0195 pair1416 2 64 25 66 0 0 0 0 0 pair_query0195.permutations pair_query1416.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0195 pair1416 195 1416 154 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1416 holo_map154 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    66 64 34 1 2 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 25 64 184 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query1739 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 25 66 2 184 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4313 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 66 25 2 34 1 29 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4354 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0195_1681 :
    rowColumnCheck integerGrams directData pair0195 1681 = true :=
  row_decoded_column integerGrams directData pair0195 pair1681 1681 pair_query1681.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1681 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0195 pair1681 2 64 32 65 0 0 0 0 0 pair_query0195.permutations pair_query1681.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0195 pair1681 195 1681 154 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1681 holo_map154 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32
    65 64 32 1 2 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 32 64 186 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query2208 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 32 65 2 186 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4320 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 32 2 32 1 39 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0195_1887 :
    rowColumnCheck integerGrams directData pair0195 1887 = true :=
  row_decoded_column integerGrams directData pair0195 pair1887 1887 pair_query1887.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair1887 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0195 pair1887 2 64 39 54 0 0 0 0 0 pair_query0195.permutations pair_query1887.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0195 pair1887 195 1887 154 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0195 pair_query1887 holo_map154 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 54 64 1 1 2 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 54 39 64 155 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query2677 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 39 54 2 155 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4327 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 39 2 1 1 37 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4342 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0195_2007 :
    rowColumnCheck integerGrams directData pair0195 2007 = true :=
  row_decoded_column integerGrams directData pair0195 pair2007 2007 pair_query2007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0195 pair2007 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0195 pair2007 2 64 44 49 0 0 0 0 0 pair_query0195.permutations pair_query2007.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0195 pair2007 195 2007 154 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0195 pair_query2007 holo_map154 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    44 49 64 139 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query3347 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 44 64 17 1 2 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 49 2 17 1 37 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4332 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 49 44 2 139 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4337 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0196_0196 :
    rowColumnCheck integerGrams directData pair0196 196 = true :=
  row_decoded_column integerGrams directData pair0196 pair0196 196 pair_query0196.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair0196 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0196 pair0196 2 65 2 65 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0196.permutations
    pair_query0196.permutations (row_hnum_of_cached_queries integerGrams directData pair0196 pair0196 196 196 186 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0196
    pair_query0196 holo_map186 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 65 65 0 0 2 65 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0199 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 65 2 65 186 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0199 ordered_query0199 First066Data.first066_mixed_map186
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 2 65 2 186 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4357 ordered_query4357 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 65 2 2 0 0 65 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4420 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4357 (by decide +kernel) )) scalar030_06)

theorem coefficient_0196_1101 :
    rowColumnCheck integerGrams directData pair0196 1101 = true :=
  row_decoded_column integerGrams directData pair0196 pair1101 1101 pair_query1101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0196 pair1101 2 65 18 66 0 0 0 0 0 pair_query0196.permutations pair_query1101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0196 pair1101 196 1101 186 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1101 holo_map186 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 66 65 2 1 2 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 18 65 184 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query1271 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 18 66 2 184 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4373 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 18 2 2 1 29 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4421 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0196_1324 :
    rowColumnCheck integerGrams directData pair0196 1324 = true :=
  row_decoded_column integerGrams directData pair0196 pair1324 1324 pair_query1324.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1324 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0196
    pair1324 2 65 23 59 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0196.permutations pair_query1324.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0196 pair1324 196 1324 186 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1324 holo_map186
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 59 65 170 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59 23 65 16 1 2 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0193 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 59 2 16 1 18 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4378
    ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 23 2 170 2 16 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4414 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0196_1368 :
    rowColumnCheck integerGrams directData pair0196 1368 = true :=
  row_decoded_column integerGrams directData pair0196 pair1368 1368 pair_query1368.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1368 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0196 pair1368 2 65 24 60 0 0 0 0 0 pair_query0196.permutations pair_query1368.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0196 pair1368 196 1368 186 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1368 holo_map186 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    24 60 65 162 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 24 65 24 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query1673 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 24 60 2 24 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4379 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 24 2 162 2 16 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4415 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0196_1407 :
    rowColumnCheck integerGrams directData pair0196 1407 = true :=
  row_decoded_column integerGrams directData pair0196 pair1407 1407 pair_query1407.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1407 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0196
    pair1407 2 65 25 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0196.permutations pair_query1407.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0196 pair1407 196 1407 186 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1407 holo_map186
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 57 65 34 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0159 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57
    25 65 152 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0191 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25 57 2 152 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510
    IntegerQuarticData.mixed2 ordered_query4380 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 57 25 2 34 1 19 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4412 ordered_query1677 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772 (by decide +kernel) )) scalar030_03)

theorem coefficient_0196_1449 :
    rowColumnCheck integerGrams directData pair0196 1449 = true :=
  row_decoded_column integerGrams directData pair0196 pair1449 1449 pair_query1449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1449 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0196 pair1449 2 65 26 58 0 0 0 0 0 pair_query0196.permutations pair_query1449.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0196 pair1449 196 1449 186 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1449 holo_map186 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 58 65 42 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 58 26 65 144 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26 58 2 144 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4381 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 58 26 2 42 2 16 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4413 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0196_1680 :
    rowColumnCheck integerGrams directData pair0196 1680 = true :=
  row_decoded_column integerGrams directData pair0196 pair1680 1680 pair_query1680.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1680 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0196 pair1680 2 65 32 64 0 0 0 0 0 pair_query0196.permutations pair_query1680.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0196 pair1680 196 1680 186 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1680 holo_map186 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    32 64 65 32 1 2 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 32 65 154 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query2209 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 32 64 2 154 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4387 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 32 2 32 1 29 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0196_1888 :
    rowColumnCheck integerGrams directData pair0196 1888 = true :=
  row_decoded_column integerGrams directData pair0196 pair1888 1888 pair_query1888.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair1888 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0196 pair1888 2 65 39 55 0 0 0 0 0 pair_query0196.permutations pair_query1888.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0196 pair1888 196 1888 186 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0196 pair_query1888 holo_map186 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 55 65 1 1 2 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 39 65 187 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query2678 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 39 55 2 187 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4394 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 39 2 1 1 38 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4410 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0196_2029 :
    rowColumnCheck integerGrams directData pair0196 2029 = true :=
  row_decoded_column integerGrams directData pair0196 pair2029 2029 pair_query2029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0196 pair2029 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0196 pair2029 2 65 45 49 0 0 0 0 0 pair_query0196.permutations pair_query2029.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0196 pair2029 196 2029 186 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0196 pair_query2029 holo_map186 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    45 49 65 171 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query3348 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 45 65 17 1 2 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 49 2 17 1 38 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4400 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 49 45 2 171 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4404 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0197_0197 :
    rowColumnCheck integerGrams directData pair0197 197 = true :=
  row_decoded_column integerGrams directData pair0197 pair0197 197 pair_query0197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair0197 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0197 pair0197 2 66 2 66 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0197.permutations
    pair_query0197.permutations (row_hnum_of_cached_queries integerGrams directData pair0197 pair0197 197 197 184 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0197
    pair_query0197 holo_map184 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 66 66 0 0 2 66 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0200 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 66 2 66 184 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0200 ordered_query0200 First066Data.first066_mixed_map184
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 2 66 2 184 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4424 ordered_query4424 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 66 2 2 0 0 66 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4488 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4424 (by decide +kernel) )) scalar030_06)

theorem coefficient_0197_1100 :
    rowColumnCheck integerGrams directData pair0197 1100 = true :=
  row_decoded_column integerGrams directData pair0197 pair1100 1100 pair_query1100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0197 pair1100 2 66 18 65 0 0 0 0 0 pair_query0197.permutations pair_query1100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0197 pair1100 197 1100 184 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1100 holo_map184 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 65 66 2 1 2 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 18 66 186 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query1272 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 18 65 2 186 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4440 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 65 18 2 2 1 39 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4487 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0197_1414 :
    rowColumnCheck integerGrams directData pair0197 1414 = true :=
  row_decoded_column integerGrams directData pair0197 pair1414 1414 pair_query1414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1414 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0197 pair1414 2 66 25 64 0 0 0 0 0 pair_query0197.permutations pair_query1414.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0197 pair1414 197 1414 184 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1414 holo_map184 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    25 64 66 34 1 2 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 25 66 154 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query1741 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 25 64 2 154 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4447 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 25 2 34 1 39 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4486 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0197_1604 :
    rowColumnCheck integerGrams directData pair0197 1604 = true :=
  row_decoded_column integerGrams directData pair0197 pair1604 1604 pair_query1604.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1604 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0197
    pair1604 2 66 30 59 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0197.permutations pair_query1604.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0197 pair1604 197 1604 184 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1604 holo_map184
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 59 66 168 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 59
    30 66 16 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0193 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 59 2 16 1 19 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query4452 ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 59 30 2 168 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4481 ordered_query2012 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) )) scalar030_04)

theorem coefficient_0197_1641 :
    rowColumnCheck integerGrams directData pair0197 1641 = true :=
  row_decoded_column integerGrams directData pair0197 pair1641 1641 pair_query1641.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1641 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0197 pair1641 2 66 31 60 0 0 0 0 0 pair_query0197.permutations pair_query1641.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0197 pair1641 197 1641 184 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1641 holo_map184 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    31 60 66 160 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 31 66 24 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query2143 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 31 60 2 24 2 16 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4453 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 60 31 2 160 2 16 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4482 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0197_1673 :
    rowColumnCheck integerGrams directData pair0197 1673 = true :=
  row_decoded_column integerGrams directData pair0197 pair1673 1673 pair_query1673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1673 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0197
    pair1673 2 66 32 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0197.permutations pair_query1673.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0197 pair1673 197 1673 184 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1673 holo_map184
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 57 66 32 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0166 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57
    32 66 152 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0191 ordered_query2210 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 32 57 2 152 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510
    IntegerQuarticData.mixed2 ordered_query4454 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 57 32 2 32 1 19 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4479 ordered_query2146 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772 (by decide +kernel) )) scalar030_03)

theorem coefficient_0197_1708 :
    rowColumnCheck integerGrams directData pair0197 1708 = true :=
  row_decoded_column integerGrams directData pair0197 pair1708 1708 pair_query1708.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1708 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0197 pair1708 2 66 33 58 0 0 0 0 0 pair_query0197.permutations pair_query1708.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0197 pair1708 197 1708 184 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1708 holo_map184 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 58 66 40 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query3952 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 58 33 66 144 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33 58 2 144 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4455 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 58 33 2 40 2 16 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4480 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0197_1889 :
    rowColumnCheck integerGrams directData pair0197 1889 = true :=
  row_decoded_column integerGrams directData pair0197 pair1889 1889 pair_query1889.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1889 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0197 pair1889 2 66 39 56 0 0 0 0 0 pair_query0197.permutations pair_query1889.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0197 pair1889 197 1889 184 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1889 holo_map184 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 56 66 1 1 2 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 39 66 185 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query2679 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 39 56 2 185 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4461 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 39 2 1 1 39 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0197_2050 :
    rowColumnCheck integerGrams directData pair0197 2050 = true :=
  row_decoded_column integerGrams directData pair0197 pair2050 2050 pair_query2050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair2050 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0197 pair2050 2 66 46 49 0 0 0 0 0 pair_query0197.permutations pair_query2050.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0197 pair2050 197 2050 184 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0197 pair_query2050 holo_map184 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    46 49 66 169 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query3349 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 46 66 17 1 2 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 49 2 17 1 39 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4468 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 49 46 2 169 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4471 ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
