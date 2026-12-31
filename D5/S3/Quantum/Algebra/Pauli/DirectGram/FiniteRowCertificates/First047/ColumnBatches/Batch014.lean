/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch014
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch014.coefficient_2081_2116
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2081_2116 :
    rowColumnCheck integerGrams directData pair2081 2116 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair2116
    2116 pair_query2116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair2116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair2116
      47 60 49 58 0
      0 0 0 0
      pair_query2081.permutations pair_query2116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair2116
        2081 2116 129 2 10 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query2116
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 58 60
        136 1 8 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 49 60
        9 2 20 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 58 47
        9 2 27 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4069 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 49 47
        136 1 39 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1578 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2081_2132 :
    rowColumnCheck integerGrams directData pair2081 2132 = true := by
  apply row_decoded_column integerGrams directData pair2081 pair2132
    2132 pair_query2132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2081 pair2132
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2081 pair2132
      47 60 50 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query2081.permutations pair_query2132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2081 pair2132
        2081 2132 129 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2081 pair_query2132
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 57 60
        128 1 8 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 50 60
        1 1 20 23 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 57 47
        1 1 33 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4070 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 50 47
        128 1 19 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0778 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_2082_0041 :
    rowColumnCheck integerGrams directData pair2082 41 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair0041
    41 pair_query0041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0041
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair0041
      47 61 0 41 0
      0 0 0 0
      pair_query2082.permutations pair_query0041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair0041
        2082 41 5 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0041
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 41 61
        17 1 10 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 0 61
        20 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 41 47
        20 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4087 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 0 47
        17 1 34 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1360 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_0295 :
    rowColumnCheck integerGrams directData pair2082 295 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair0295
    295 pair_query0295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0295
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair0295
      47 61 4 37 0
      0 0 0 0
      pair_query2082.permutations pair_query0295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair0295
        2082 295 5 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0295
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 37 61
        21 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 4 61
        16 1 20 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 37 47
        16 1 14 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 4 47
        21 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_0358 :
    rowColumnCheck integerGrams directData pair2082 358 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair0358
    358 pair_query0358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0358
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair0358
      47 61 5 38 0
      0 0 0 0
      pair_query2082.permutations pair_query0358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair0358
        2082 358 5 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0358
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 38 61
        29 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3154 ordered_query2607
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 5 61
        24 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 38 47
        24 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4092 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 38 5 47
        29 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4125 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_0420 :
    rowColumnCheck integerGrams directData pair2082 420 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair0420
    420 pair_query0420.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0420
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair0420
      47 61 6 39 0
      0 0 0 0
      pair_query2082.permutations pair_query0420.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair0420
        2082 420 5 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0420
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 39 61
        157 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3155 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 6 61
        152 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 39 47
        152 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 6 47
        157 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_0481 :
    rowColumnCheck integerGrams directData pair2082 481 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair0481
    481 pair_query0481.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0481
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair0481
      47 61 7 40 0
      0 0 0 0
      pair_query2082.permutations pair_query0481.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair0481
        2082 481 5 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0481
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 40 61
        149 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3156 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 7 61
        144 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 40 47
        144 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4094 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 7 47
        149 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4127 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_0543 :
    rowColumnCheck integerGrams directData pair2082 543 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair0543
    543 pair_query0543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0543
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair0543
      47 61 8 43 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query2082.permutations pair_query0543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair0543
        2082 543 5 2 10 8 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0543
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 43 61
        85 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 8 61
        80 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 43 47
        80 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4095 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 8 47
        85 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_2082_0768 :
    rowColumnCheck integerGrams directData pair2082 768 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair0768
    768 pair_query0768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair0768
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair0768
      47 61 12 42 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query2082.permutations pair_query0768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair0768
        2082 768 5 2 10 9 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query0768
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 42 61
        81 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3161 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 12 61
        84 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3191 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 42 47
        84 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4099 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 12 47
        81 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_2082_1174 :
    rowColumnCheck integerGrams directData pair2082 1174 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair1174
    1174 pair_query1174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair1174
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair1174
      47 61 20 44 0
      0 0 0 0
      pair_query2082.permutations pair_query1174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair1174
        2082 1174 5 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query1174
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 44 61
        23 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3169 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 20 61
        18 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 44 47
        18 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 20 47
        23 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4131 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_1476 :
    rowColumnCheck integerGrams directData pair2082 1476 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair1476
    1476 pair_query1476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair1476
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair1476
      47 61 27 45 0
      0 0 0 0
      pair_query2082.permutations pair_query1476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair1476
        2082 1476 5 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query1476
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 45 61
        55 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 27 61
        50 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 45 47
        50 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 27 47
        55 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_1729 :
    rowColumnCheck integerGrams directData pair2082 1729 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair1729
    1729 pair_query1729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair1729
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair1729
      47 61 34 46 0
      0 0 0 0
      pair_query2082.permutations pair_query1729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair1729
        2082 1729 5 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query1729
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 34 46 61
        53 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3183 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 34 61
        48 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 46 47
        48 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 34 47
        53 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4133 ordered_query2325
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_2082 :
    rowColumnCheck integerGrams directData pair2082 2082 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair2082
    2082 pair_query2082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair2082
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair2082
      47 61 47 61 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query2082.permutations pair_query2082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair2082
        2082 2082 5 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query2082
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 61 61
        0 0 47 61 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 47 61
        5 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 61 47
        5 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 47 47
        0 0 61 47 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4134 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_2082_2148 :
    rowColumnCheck integerGrams directData pair2082 2148 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair2148
    2148 pair_query2148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair2148
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair2148
      47 61 51 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query2082.permutations pair_query2148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair2148
        2082 2148 5 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query2148
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 57 61
        4 1 8 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 51 61
        1 1 20 24 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 57 47
        1 1 34 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4138 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 51 47
        4 1 19 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0778 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_2082_2169 :
    rowColumnCheck integerGrams directData pair2082 2169 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair2169
    2169 pair_query2169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair2169
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair2169
      47 61 52 63 0
      0 0 0 0
      pair_query2082.permutations pair_query2169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair2169
        2082 2169 5 2 10 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query2169
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 63 61
        68 1 8 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 52 61
        65 2 20 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 63 47
        65 2 27 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 52 47
        68 1 29 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1178 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2082_2182 :
    rowColumnCheck integerGrams directData pair2082 2182 = true := by
  apply row_decoded_column integerGrams directData pair2082 pair2182
    2182 pair_query2182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2082 pair2182
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2082 pair2182
      47 61 53 62 0
      0 0 0 0
      pair_query2082.permutations pair_query2182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2082 pair2182
        2082 2182 5 2 10 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2082 pair_query2182
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 62 61
        64 1 8 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 53 61
        69 2 20 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3211 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 62 47
        69 2 26 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4140 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 53 47
        64 1 39 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1578 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_0042 :
    rowColumnCheck integerGrams directData pair2083 42 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair0042
    42 pair_query0042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0042
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair0042
      47 62 0 42 0
      0 0 0 0
      pair_query2083.permutations pair_query0042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair0042
        2083 42 69 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0042
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 42 62
        17 1 10 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 0 62
        84 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3191 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 42 47
        84 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4154 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 0 47
        17 1 35 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_0301 :
    rowColumnCheck integerGrams directData pair2083 301 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair0301
    301 pair_query0301.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0301
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair0301
      47 62 4 43 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query2083.permutations pair_query0301.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair0301
        2083 301 69 2 10 8 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0301
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 43 62
        21 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3153 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 4 62
        80 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3192 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 43 47
        80 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4158 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 4 47
        21 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_2083_0537 :
    rowColumnCheck integerGrams directData pair2083 537 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair0537
    537 pair_query0537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0537
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair0537
      47 62 8 37 0
      0 0 0 0
      pair_query2083.permutations pair_query0537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair0537
        2083 537 69 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0537
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 37 62
        85 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 8 62
        16 1 20 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0805 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 37 47
        16 1 15 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 8 47
        85 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2083_0596 :
    rowColumnCheck integerGrams directData pair2083 596 = true := by
  apply row_decoded_column integerGrams directData pair2083 pair0596
    596 pair_query0596.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2083 pair0596
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2083 pair0596
      47 62 9 38 0
      0 0 0 0
      pair_query2083.permutations pair_query0596.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2083 pair0596
        2083 596 69 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2083 pair_query0596
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 9 38 62
        93 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3158 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 9 62
        24 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 38 47
        24 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4163 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 9 47
        93 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4192 ordered_query0650
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
