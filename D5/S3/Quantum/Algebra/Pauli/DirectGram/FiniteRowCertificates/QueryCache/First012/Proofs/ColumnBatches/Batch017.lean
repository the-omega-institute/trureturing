/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch017.coefficient_0760_1957
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0760_1957 :
    rowColumnCheck integerGrams directData pair0760 1957 = true := by
  apply row_decoded_column integerGrams directData pair0760 pair1957
    1957 pair_query1957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0760 pair1957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0760 pair1957
      12 34 42 46 0
      0 0 0 0
      pair_query0760.permutations pair_query1957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0760 pair1957
        760 1957 100 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0760 pair_query1957
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 42 46 34
        5 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0846 ordered_query3116
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 46 42 34
        97 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0850 ordered_query2848
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 42 46 12
        97 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2320 ordered_query3094
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 46 42 12
        5 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2324 ordered_query2826
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0760_2162 :
    rowColumnCheck integerGrams directData pair0760 2162 = true := by
  apply row_decoded_column integerGrams directData pair0760 pair2162
    2162 pair_query2162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0760 pair2162
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0760 pair2162
      12 34 52 56 0
      0 0 0 0
      pair_query0760.permutations pair_query2162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0760 pair2162
        760 2162 100 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0760 pair_query2162
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 52 56 34
        21 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0856 ordered_query3786
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 56 52 34
        113 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0860 ordered_query3518
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 52 56 12
        113 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2330 ordered_query3764
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 56 52 12
        21 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2334 ordered_query3496
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0760_2267 :
    rowColumnCheck integerGrams directData pair0760 2267 = true := by
  apply row_decoded_column integerGrams directData pair0760 pair2267
    2267 pair_query2267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0760 pair2267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0760 pair2267
      12 34 62 66 0
      0 0 0 0
      pair_query0760.permutations pair_query2267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0760 pair2267
        760 2267 100 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0760 pair_query2267
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 62 66 34
        20 2 9 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0866 ordered_query4456
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 66 62 34
        112 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0870 ordered_query4188
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 62 66 12
        112 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2340 ordered_query4434
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 66 62 12
        20 2 7 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2344 ordered_query4166
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_0034 :
    rowColumnCheck integerGrams directData pair0761 34 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair0034
    34 pair_query0034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair0034
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair0034
      12 35 0 34 0
      0 0 0 0
      pair_query0761.permutations pair_query0034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair0034
        761 34 36 2 9 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query0034
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 34 35
        64 1 10 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0804 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 34 0 35
        100 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0838 ordered_query0035
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 0 34 12
        100 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2345 ordered_query2290
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 0 12
        64 1 26 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2379 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1040 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_0288 :
    rowColumnCheck integerGrams directData pair0761 288 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair0288
    288 pair_query0288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair0288
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair0288
      12 35 4 30 0
      0 0 0 0
      pair_query0761.permutations pair_query0288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair0288
        761 288 36 2 9 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query0288
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 4 30 35
        68 1 30 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0808 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 30 4 35
        96 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0834 ordered_query0303
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 4 30 12
        96 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2349 ordered_query2022
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 4 12
        68 1 16 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2375 ordered_query0280
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0660 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_0351 :
    rowColumnCheck integerGrams directData pair0761 351 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair0351
    351 pair_query0351.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair0351
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair0351
      12 35 5 31 0
      0 0 0 0
      pair_query0761.permutations pair_query0351.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair0351
        761 351 36 2 9 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query0351
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 5 31 35
        76 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0809 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 31 5 35
        104 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0835 ordered_query0370
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 5 31 12
        104 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2350 ordered_query2089
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 5 12
        76 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2376 ordered_query0347
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_0413 :
    rowColumnCheck integerGrams directData pair0761 413 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair0413
    413 pair_query0413.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair0413
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair0413
      12 35 6 32 0
      0 0 0 0
      pair_query0761.permutations pair_query0413.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair0413
        761 413 36 2 9 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query0413
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 32 35
        204 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0810 ordered_query2179
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 32 6 35
        232 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0836 ordered_query0437
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 6 32 12
        232 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2351 ordered_query2156
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 32 6 12
        204 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2377 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_0474 :
    rowColumnCheck integerGrams directData pair0761 474 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair0474
    474 pair_query0474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair0474
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair0474
      12 35 7 33 0
      0 0 0 0
      pair_query0761.permutations pair_query0474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair0474
        761 474 36 2 9 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query0474
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 33 35
        196 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query2246
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 33 7 35
        224 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0837 ordered_query0504
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 7 33 12
        224 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2352 ordered_query2223
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 33 7 12
        196 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2378 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_0536 :
    rowColumnCheck integerGrams directData pair0761 536 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair0536
    536 pair_query0536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair0536
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair0536
      12 35 8 36 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0761.permutations pair_query0536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair0536
        761 536 36 2 9 8 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query0536
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 8 36 35
        4 1 30 36 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0812 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 8 35
        32 1 6 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 36 12
        32 1 15 16 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 8 12
        4 1 26 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2381 ordered_query0548
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0761_0761 :
    rowColumnCheck integerGrams directData pair0761 761 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair0761
    761 pair_query0761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair0761
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair0761
      12 35 12 35 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0761.permutations pair_query0761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair0761
        761 761 36 2 9 9 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query0761
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 35 35
        0 0 12 35 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 35 12 35
        36 2 9 9 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0839 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 35 12
        36 2 18 18 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query2357
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 12 12
        0 0 35 12 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2380 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2357 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0761_0963 :
    rowColumnCheck integerGrams directData pair0761 963 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair0963
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair0963
      12 35 16 27 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0761.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair0963
        761 963 36 2 9 11 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 16 27 35
        66 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0820 ordered_query1844
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 27 16 35
        102 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0831 ordered_query1107
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 16 27 12
        102 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2361 ordered_query1821
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 27 16 12
        66 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2372 ordered_query1084
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0761_1153 :
    rowColumnCheck integerGrams directData pair0761 1153 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair1153
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair1153
      12 35 20 23 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0761.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair1153
        761 1153 36 2 9 10 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 20 23 35
        70 2 9 20 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0824 ordered_query1576
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 23 20 35
        98 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0827 ordered_query1375
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 20 23 12
        98 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2365 ordered_query1553
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 23 20 12
        70 2 25 18 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2368 ordered_query1352
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0761_1205 :
    rowColumnCheck integerGrams directData pair0761 1205 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair1205
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair1205
      12 35 21 29 0
      0 0 0 0
      pair_query0761.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair1205
        761 1205 36 2 9 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 21 29 35
        6 2 9 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0825 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 21 35
        34 1 6 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 29 12
        34 1 35 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2366 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 21 12
        6 2 26 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2374 ordered_query1419
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_1249 :
    rowColumnCheck integerGrams directData pair0761 1249 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair1249
    1249 pair_query1249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair1249
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair1249
      12 35 22 28 0
      0 0 0 0
      pair_query0761.permutations pair_query1249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair1249
        761 1249 36 2 9 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query1249
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 28 35
        2 1 6 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 28 22 35
        38 2 9 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0832 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 28 12
        38 2 26 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2367 ordered_query1888
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 22 12
        2 1 35 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2373 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1416 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_1932 :
    rowColumnCheck integerGrams directData pair0761 1932 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair1932
    1932 pair_query1932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair1932
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair1932
      12 35 41 46 0
      0 0 0 0
      pair_query0761.permutations pair_query1932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair1932
        761 1932 36 2 9 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query1932
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 41 46 35
        69 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0845 ordered_query3117
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 46 41 35
        97 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0850 ordered_query2782
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 41 46 12
        97 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2386 ordered_query3094
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 46 41 12
        69 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2391 ordered_query2759
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_2147 :
    rowColumnCheck integerGrams directData pair0761 2147 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair2147
    2147 pair_query2147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair2147
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair2147
      12 35 51 56 0
      0 0 0 0
      pair_query0761.permutations pair_query2147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair2147
        761 2147 36 2 9 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query2147
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 51 56 35
        85 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0855 ordered_query3787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 56 51 35
        113 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0860 ordered_query3452
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 51 56 12
        113 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2396 ordered_query3764
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 56 51 12
        85 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2401 ordered_query3429
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0761_2262 :
    rowColumnCheck integerGrams directData pair0761 2262 = true := by
  apply row_decoded_column integerGrams directData pair0761 pair2262
    2262 pair_query2262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0761 pair2262
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0761 pair2262
      12 35 61 66 0
      0 0 0 0
      pair_query0761.permutations pair_query2262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0761 pair2262
        761 2262 36 2 9 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0761 pair_query2262
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 61 66 35
        84 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0865 ordered_query4457
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 66 61 35
        112 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0870 ordered_query4122
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 61 66 12
        112 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2406 ordered_query4434
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 66 61 12
        84 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2411 ordered_query4099
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0762_0030 :
    rowColumnCheck integerGrams directData pair0762 30 = true := by
  apply row_decoded_column integerGrams directData pair0762 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair0030
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0762 pair0030
      12 36 0 30 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0762.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0762 pair0030
        762 30 32 1 6 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0762 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 30 36
        64 1 10 6 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0804 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 30 0 36
        96 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0834 ordered_query0036
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 0 30 12
        96 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2412 ordered_query2022
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 0 12
        64 1 16 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2442 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0640 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0762_0097 :
    rowColumnCheck integerGrams directData pair0762 97 = true := by
  apply row_decoded_column integerGrams directData pair0762 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0762 pair0097
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0762 pair0097
      12 36 1 31 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0762.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0762 pair0097
        762 97 32 1 6 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0762 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 1 31 36
        72 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0805 ordered_query2113
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 31 1 36
        104 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0835 ordered_query0103
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 1 31 12
        104 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2413 ordered_query2089
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 31 1 12
        72 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2443 ordered_query0079
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
