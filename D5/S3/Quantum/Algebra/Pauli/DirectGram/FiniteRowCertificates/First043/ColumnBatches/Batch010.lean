/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch010.coefficient_1991_1803
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1991_1803 :
    rowColumnCheck integerGrams directData pair1991 1803 = true := by
  apply row_decoded_column integerGrams directData pair1991 pair1803
    1803 pair_query1803.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1991 pair1803
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1991 pair1803
      43 56 36 57 0
      0 0 0 0
      pair_query1991.permutations pair_query1803.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1991 pair1803
        1991 1803 112 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1991 pair_query1803
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 36 57 56
        33 2 16 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2917 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 36 56
        81 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2938 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 57 43
        81 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3788 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 36 43
        33 2 21 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query2455
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1991_1991 :
    rowColumnCheck integerGrams directData pair1991 1991 = true := by
  apply row_decoded_column integerGrams directData pair1991 pair1991
    1991 pair_query1991.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1991 pair1991
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1991 pair1991
      43 56 43 56 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1991.permutations pair_query1991.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1991 pair1991
        1991 1991 112 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1991 pair_query1991
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 56 56
        0 0 43 56 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2937 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 56 43 56
        112 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2937 ordered_query2937
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 43 56 43
        112 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3795 ordered_query3795
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 43 43
        0 0 56 43 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3795 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1991_2054 :
    rowColumnCheck integerGrams directData pair1991 2054 = true := by
  apply row_decoded_column integerGrams directData pair1991 pair2054
    2054 pair_query2054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1991 pair2054
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1991 pair2054
      43 56 46 53 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1991.permutations pair_query2054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1991 pair2054
        1991 2054 112 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1991 pair_query2054
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 53 56
        96 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2927 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 46 56
        16 1 36 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 53 43
        16 1 29 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 46 43
        96 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3805 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1992_0053 :
    rowColumnCheck integerGrams directData pair1992 53 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair0053
    53 pair_query0053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair0053
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair0053
      43 57 0 53 0
      0 0 0 0
      pair_query1992.permutations pair_query0053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair0053
        1992 53 81 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query0053
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 0 53 57
        65 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2881 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 0 57
        16 1 36 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 53 43
        16 1 10 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 0 43
        65 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query0043
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_0310 :
    rowColumnCheck integerGrams directData pair1992 310 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair0310
    310 pair_query0310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair0310
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair0310
      43 57 4 52 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1992.permutations pair_query0310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair0310
        1992 310 81 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query0310
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 4 52 57
        69 2 19 21 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2885 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 4 57
        20 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 52 43
        20 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 4 43
        69 2 24 8 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query0311
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1992_0551 :
    rowColumnCheck integerGrams directData pair1992 551 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair0551
    551 pair_query0551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair0551
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair0551
      43 57 8 51 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1992.permutations pair_query0551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair0551
        1992 551 81 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query0551
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 51 57
        5 2 19 21 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2889 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 51 8 57
        84 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2932 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 51 43
        84 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3827 ordered_query3460
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 8 43
        5 2 24 8 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3870 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1992_0773 :
    rowColumnCheck integerGrams directData pair1992 773 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair0773
    773 pair_query0773.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair0773
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair0773
      43 57 12 47 0
      0 0 0 0
      pair_query1992.permutations pair_query0773.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair0773
        1992 773 81 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query0773
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 47 57
        1 1 16 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2893 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 47 12 57
        80 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2928 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 47 43
        80 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query3192
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 12 43
        1 1 30 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1206 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_0828 :
    rowColumnCheck integerGrams directData pair1992 828 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair0828
    828 pair_query0828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair0828
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair0828
      43 57 13 48 0
      0 0 0 0
      pair_query1992.permutations pair_query0828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair0828
        1992 828 81 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query0828
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 13 48 57
        9 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2894 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 48 13 57
        88 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2929 ordered_query0928
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 13 48 43
        88 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3832 ordered_query3259
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 13 43
        9 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query0914
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_0882 :
    rowColumnCheck integerGrams directData pair1992 882 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair0882
    882 pair_query0882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair0882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair0882
      43 57 14 49 0
      0 0 0 0
      pair_query1992.permutations pair_query0882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair0882
        1992 882 81 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query0882
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 14 49 57
        137 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2895 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 49 14 57
        216 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2930 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 49 43
        216 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query3326
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 14 43
        137 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query0981
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_0935 :
    rowColumnCheck integerGrams directData pair1992 935 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair0935
    935 pair_query0935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair0935
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair0935
      43 57 15 50 0
      0 0 0 0
      pair_query1992.permutations pair_query0935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair0935
        1992 935 81 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query0935
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 15 50 57
        129 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2896 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 50 15 57
        208 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2931 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 50 43
        208 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query3393
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 15 43
        129 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query1048
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_1275 :
    rowColumnCheck integerGrams directData pair1992 1275 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair1275
    1275 pair_query1275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair1275
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair1275
      43 57 22 54 0
      0 0 0 0
      pair_query1992.permutations pair_query1275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair1275
        1992 1275 81 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query1275
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 22 54 57
        3 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2903 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 54 22 57
        82 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2935 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 54 43
        82 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3841 ordered_query3661
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 22 43
        3 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query1517
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_1563 :
    rowColumnCheck integerGrams directData pair1992 1563 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair1563
    1563 pair_query1563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair1563
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair1563
      43 57 29 55 0
      0 0 0 0
      pair_query1992.permutations pair_query1563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair1563
        1992 1563 81 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query1563
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 29 55 57
        35 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2910 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 55 29 57
        114 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2936 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 55 43
        114 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3848 ordered_query3728
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 29 43
        35 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query1986
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_1802 :
    rowColumnCheck integerGrams directData pair1992 1802 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair1802
    1802 pair_query1802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair1802
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair1802
      43 57 36 56 0
      0 0 0 0
      pair_query1992.permutations pair_query1802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair1802
        1992 1802 81 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query1802
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 36 56 57
        33 2 16 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2917 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 56 36 57
        112 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2937 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 56 43
        112 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3855 ordered_query3795
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 36 43
        33 2 24 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2455
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_1839 :
    rowColumnCheck integerGrams directData pair1992 1839 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair1839
    1839 pair_query1839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair1839
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair1839
      43 57 37 63 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1992.permutations pair_query1839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair1839
        1992 1839 81 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query1839
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 63 57
        64 1 17 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 37 57
        17 1 26 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2944 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 63 43
        17 1 30 36 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 37 43
        64 1 9 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0367 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1992_1948 :
    rowColumnCheck integerGrams directData pair1992 1948 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair1948
    1948 pair_query1948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair1948
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair1948
      43 57 41 62 0
      0 0 0 0
      pair_query1992.permutations pair_query1948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair1948
        1992 1948 81 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query1948
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 62 57
        68 1 37 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 41 57
        21 2 23 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2943 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 62 43
        21 2 24 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 41 43
        68 1 9 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0387 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_1972 :
    rowColumnCheck integerGrams directData pair1992 1972 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair1972
    1972 pair_query1972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair1972
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair1972
      43 57 42 61 0
      0 0 0 0
      pair_query1992.permutations pair_query1972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair1972
        1992 1972 81 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query1972
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 61 57
        4 1 37 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 42 57
        85 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2942 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 61 43
        85 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 42 43
        4 1 9 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0387 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1992_1992 :
    rowColumnCheck integerGrams directData pair1992 1992 = true := by
  apply row_decoded_column integerGrams directData pair1992 pair1992
    1992 pair_query1992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1992 pair1992
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1992 pair1992
      43 57 43 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1992.permutations pair_query1992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1992 pair1992
        1992 1992 81 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1992 pair_query1992
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 57 57
        0 0 43 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2924 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 43 57
        81 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2938 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 57 43
        81 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 43 43
        0 0 57 43 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3862 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1993_0119 :
    rowColumnCheck integerGrams directData pair1993 119 = true := by
  apply row_decoded_column integerGrams directData pair1993 pair0119
    119 pair_query0119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1993 pair0119
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1993 pair0119
      43 58 1 53 0
      0 0 0 0
      pair_query1993.permutations pair_query0119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1993 pair0119
        1993 119 89 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1993 pair_query0119
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 1 53 58
        73 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2882 ordered_query3609
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 1 58
        16 1 36 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 53 43
        16 1 11 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 53 1 43
        73 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3939 ordered_query0110
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1993_0372 :
    rowColumnCheck integerGrams directData pair1993 372 = true := by
  apply row_decoded_column integerGrams directData pair1993 pair0372
    372 pair_query0372.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1993 pair0372
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1993 pair0372
      43 58 5 52 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1993.permutations pair_query0372.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1993 pair0372
        1993 372 89 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1993 pair_query0372
        holo_map089 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 5 52 58
        77 3 13 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2886 ordered_query3542
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 5 58
        20 2 27 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 52 43
        20 2 11 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3891 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 52 5 43
        77 3 16 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3938 ordered_query0378
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
