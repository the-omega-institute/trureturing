/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch045
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch045.coefficient_0197_1673
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0197_1673 :
    rowColumnCheck integerGrams directData pair0197 1673 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1673
    1673 pair_query1673.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1673
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1673
      2 66 32 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0197.permutations pair_query1673.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1673
        197 1673 184 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1673
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 57 66
        32 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 32 66
        152 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 57 2
        152 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4454 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 32 2
        32 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4479 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0197_1708 :
    rowColumnCheck integerGrams directData pair0197 1708 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1708
    1708 pair_query1708.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1708
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1708
      2 66 33 58 0
      0 0 0 0
      pair_query0197.permutations pair_query1708.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1708
        197 1708 184 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1708
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 58 66
        40 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query3952
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 33 66
        144 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 58 2
        144 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 58 33 2
        40 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4480 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0197_1889 :
    rowColumnCheck integerGrams directData pair0197 1889 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair1889
    1889 pair_query1889.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair1889
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair1889
      2 66 39 56 0
      0 0 0 0
      pair_query0197.permutations pair_query1889.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair1889
        197 1889 184 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query1889
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 56 66
        1 1 2 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 39 66
        185 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query2679
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 39 56 2
        185 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4461 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 39 2
        1 1 39 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0197_2050 :
    rowColumnCheck integerGrams directData pair0197 2050 = true := by
  apply row_decoded_column integerGrams directData pair0197 pair2050
    2050 pair_query2050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0197 pair2050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0197 pair2050
      2 66 46 49 0
      0 0 0 0
      pair_query0197.permutations pair_query2050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0197 pair2050
        197 2050 184 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0197 pair_query2050
        holo_map184 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 49 66
        169 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query3349
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 46 66
        17 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 49 2
        17 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 49 46 2
        169 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4471 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
