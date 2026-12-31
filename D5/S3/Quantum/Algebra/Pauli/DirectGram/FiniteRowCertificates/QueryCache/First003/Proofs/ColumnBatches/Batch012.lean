/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch012.coefficient_0261_1707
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0261_1707 :
    rowColumnCheck integerGrams directData pair0261 1707 = true :=
  row_decoded_column integerGrams directData pair0261 pair1707 1707 pair_query1707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1707 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0261
    pair1707 3 66 33 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0261.permutations pair_query1707.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0261 pair1707 261 1707 176 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1707 holo_map176
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 57 66 32 1 3 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0234 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57
    33 66 144 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0258 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33 57 3 144 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510
    IntegerQuarticData.mixed2 ordered_query4455 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 57 33 3 32 1 19 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4479 ordered_query2214 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0773 (by decide +kernel) )) scalar030_03)

theorem coefficient_0261_1916 :
    rowColumnCheck integerGrams directData pair0261 1916 = true :=
  row_decoded_column integerGrams directData pair0261 pair1916 1916 pair_query1916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair1916 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0261 pair1916 3 66 40 56 0 0 0 0 0 pair_query0261.permutations pair_query1916.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0261 pair1916 261 1916 176 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0261 pair_query1916 holo_map176 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 56 66 1 1 3 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 40 66 177 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query2746 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 40 56 3 177 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4462 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 40 3 1 1 39 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0261_2051 :
    rowColumnCheck integerGrams directData pair0261 2051 = true :=
  row_decoded_column integerGrams directData pair0261 pair2051 2051 pair_query2051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0261 pair2051 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0261 pair2051 3 66 46 50 0 0 0 0 0 pair_query0261.permutations pair_query2051.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0261 pair2051 261 2051 176 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0261 pair_query2051 holo_map176 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    46 50 66 161 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query3416 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 46 66 17 1 3 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0251 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 50 3 17 1 39 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4468 ordered_query3353
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 50 46 3 161 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4472 ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
