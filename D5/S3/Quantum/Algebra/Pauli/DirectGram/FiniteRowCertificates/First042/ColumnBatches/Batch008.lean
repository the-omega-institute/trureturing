/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch008.coefficient_1963_0057
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Entries042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1963_0057 :
    rowColumnCheck integerGrams directData pair1963 57 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair0057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair0057
      42 52 0 57 0
      0 0 0 0
      pair_query1963.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair0057
        1963 57 16 1 15 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 57 52
        69 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2814 ordered_query3871
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 0 52
        85 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2871 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 57 42
        85 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3484 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 57 0 42
        69 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3541 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_0124 :
    rowColumnCheck integerGrams directData pair1963 124 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair0124
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair0124
      42 52 1 58 0
      0 0 0 0
      pair_query1963.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair0124
        1963 124 16 1 15 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 58 52
        77 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2815 ordered_query3938
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 58 1 52
        93 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2872 ordered_query0119
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 1 58 42
        93 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3485 ordered_query3928
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 58 1 42
        77 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3542 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_0190 :
    rowColumnCheck integerGrams directData pair1963 190 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair0190
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair0190
      42 52 2 59 0
      0 0 0 0
      pair_query1963.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair0190
        1963 190 16 1 15 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 59 52
        205 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2816 ordered_query4005
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 59 2 52
        221 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2873 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 59 42
        221 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3486 ordered_query3995
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 59 2 42
        205 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3543 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_0255 :
    rowColumnCheck integerGrams directData pair1963 255 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair0255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair0255
      42 52 3 60 0
      0 0 0 0
      pair_query1963.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair0255
        1963 255 16 1 15 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 60 52
        197 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2817 ordered_query4072
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 60 3 52
        213 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2874 ordered_query0253
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 3 60 42
        213 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3487 ordered_query4062
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 60 3 42
        197 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3544 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_0319 :
    rowColumnCheck integerGrams directData pair1963 319 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair0319
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair0319
      42 52 4 61 0
      0 0 0 0
      pair_query1963.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair0319
        1963 319 16 1 15 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 61 52
        65 2 18 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 4 52
        81 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2875 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 61 42
        81 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3488 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 4 42
        65 2 22 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3545 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_0562 :
    rowColumnCheck integerGrams directData pair1963 562 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair0562
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair0562
      42 52 8 62 0
      0 0 0 0
      pair_query1963.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair0562
        1963 562 16 1 15 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 62 52
        1 1 15 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2822 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 8 52
        17 1 25 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2876 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 62 42
        17 1 15 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3492 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 8 42
        1 1 25 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1005 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_0789 :
    rowColumnCheck integerGrams directData pair1963 789 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair0789
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair0789
      42 52 12 63 0
      0 0 0 0
      pair_query1963.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair0789
        1963 789 16 1 15 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 63 52
        5 2 18 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 12 52
        21 2 22 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2877 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 63 42
        21 2 18 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 12 42
        5 2 22 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3547 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_1000 :
    rowColumnCheck integerGrams directData pair1963 1000 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1000
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1000
      42 52 16 64 0
      0 0 0 0
      pair_query1963.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1000
        1963 1000 16 1 15 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 16 64 52
        71 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2830 ordered_query4340
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 64 16 52
        87 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2878 ordered_query1124
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 16 64 42
        87 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3500 ordered_query4330
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 64 16 42
        71 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3548 ordered_query1114
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_1330 :
    rowColumnCheck integerGrams directData pair1963 1330 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1330
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1330
      42 52 23 65 0
      0 0 0 0
      pair_query1963.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1330
        1963 1330 16 1 15 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 23 65 52
        103 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2837 ordered_query4407
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 65 23 52
        119 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2879 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 65 42
        119 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3507 ordered_query4397
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 65 23 42
        103 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3549 ordered_query1583
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_1611 :
    rowColumnCheck integerGrams directData pair1963 1611 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1611
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1611
      42 52 30 66 0
      0 0 0 0
      pair_query1963.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1611
        1963 1611 16 1 15 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 30 66 52
        101 3 8 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2844 ordered_query4474
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 66 30 52
        117 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2880 ordered_query2062
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 30 66 42
        117 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3514 ordered_query4464
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 66 30 42
        101 3 14 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3550 ordered_query2052
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1963_1823 :
    rowColumnCheck integerGrams directData pair1963 1823 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1823
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1823
      42 52 37 47 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1963.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1823
        1963 1823 16 1 15 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 47 52
        68 1 17 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2851 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 47 37 52
        84 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2861 ordered_query2531
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 37 47 42
        84 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3521 ordered_query3191
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 37 42
        68 1 18 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3531 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0727 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1963_1853 :
    rowColumnCheck integerGrams directData pair1963 1853 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1853
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1853
      42 52 38 48 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1963.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1853
        1963 1853 16 1 15 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 48 52
        76 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2852 ordered_query3268
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 48 38 52
        92 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2862 ordered_query2598
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 38 48 42
        92 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3522 ordered_query3258
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 48 38 42
        76 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3532 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1963_1882 :
    rowColumnCheck integerGrams directData pair1963 1882 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1882
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1882
      42 52 39 49 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1963.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1882
        1963 1882 16 1 15 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 49 52
        204 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2853 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 49 39 52
        220 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2863 ordered_query2665
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 39 49 42
        220 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3523 ordered_query3325
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 39 42
        204 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3533 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1963_1910 :
    rowColumnCheck integerGrams directData pair1963 1910 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1910
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1910
      42 52 40 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1963.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1910
        1963 1910 16 1 15 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 50 52
        196 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2854 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 50 40 52
        212 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2864 ordered_query2732
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 40 50 42
        212 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3524 ordered_query3392
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 40 42
        196 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3534 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1963_1937 :
    rowColumnCheck integerGrams directData pair1963 1937 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1937
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1937
      42 52 41 51 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1963.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1937
        1963 1937 16 1 15 14 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 51 52
        64 1 27 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 51 41 52
        80 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2865 ordered_query2799
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 41 51 42
        80 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3525 ordered_query3459
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 41 42
        64 1 28 37 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1157 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1963_1963 :
    rowColumnCheck integerGrams directData pair1963 1963 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1963
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1963
      42 52 42 52 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1963.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1963
        1963 1963 16 1 15 15 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 52 52
        0 0 42 52 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2866 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 42 52
        16 1 35 35 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 52 42
        16 1 25 25 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 42 42
        0 0 52 42 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3526 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1963_1988 :
    rowColumnCheck integerGrams directData pair1963 1988 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair1988
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair1988
      42 52 43 53 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1963.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair1988
        1963 1988 16 1 15 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 53 52
        4 1 27 38 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 43 52
        20 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2867 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 53 42
        20 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3527 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 43 42
        4 1 28 37 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1157 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1963_2012 :
    rowColumnCheck integerGrams directData pair1963 2012 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair2012
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair2012
      42 52 44 54 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1963.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair2012
        1963 2012 16 1 15 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 44 54 52
        70 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2858 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 54 44 52
        86 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2868 ordered_query3000
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 44 54 42
        86 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3528 ordered_query3660
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 44 42
        70 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3538 ordered_query2990
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1963_2035 :
    rowColumnCheck integerGrams directData pair1963 2035 = true := by
  apply row_decoded_column integerGrams directData pair1963 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1963 pair2035
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1963 pair2035
      42 52 45 55 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1963.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1963 pair2035
        1963 2035 16 1 15 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1963 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 45 55 52
        102 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2859 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 55 45 52
        118 3 16 17 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2869 ordered_query3067
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 45 55 42
        118 3 14 15 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3529 ordered_query3727
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 45 42
        102 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3539 ordered_query3057
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
