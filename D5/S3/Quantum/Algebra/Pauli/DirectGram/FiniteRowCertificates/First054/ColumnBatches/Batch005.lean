/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First054/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First054/ColumnBatches/Batch005.coefficient_2191_1626
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2191_1626 :
    rowColumnCheck integerGrams directData pair2191 1626 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair1626
    1626 pair_query1626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair1626
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair1626
      54 58 31 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2191.permutations pair_query1626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair1626
        2191 1626 11 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query1626
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 45 58
        59 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3649 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 31 58
        48 2 23 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 45 54
        48 2 11 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 31 54
        59 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2191_2104 :
    rowColumnCheck integerGrams directData pair2191 2104 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair2104
    2104 pair_query2104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair2104
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair2104
      54 58 48 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2191.permutations pair_query2104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair2104
        2191 2104 11 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query2104
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 64 58
        10 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3666 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 48 58
        1 1 27 21 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 64 54
        1 1 31 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 48 54
        10 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2191_2191 :
    rowColumnCheck integerGrams directData pair2191 2191 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair2191
    2191 pair_query2191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair2191
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair2191
      54 58 54 58 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2191.permutations pair_query2191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair2191
        2191 2191 11 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query2191
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 58 58
        0 0 54 58 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 54 58
        11 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3676 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 58 54
        11 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3940 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 54 54
        0 0 58 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3940 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2192_0175 :
    rowColumnCheck integerGrams directData pair2192 175 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair0175
    175 pair_query0175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair0175
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair0175
      54 59 2 44 0
      0 0 0 0
      pair_query2192.permutations pair_query0175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair0175
        2192 175 139 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query0175
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 44 59
        155 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 2 59
        16 1 27 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 44 54
        16 1 12 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 2 54
        155 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3997 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2192_0975 :
    rowColumnCheck integerGrams directData pair2192 975 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair0975
    975 pair_query0975.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair0975
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair0975
      54 59 16 39 0
      0 0 0 0
      pair_query2192.permutations pair_query0975.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair0975
        2192 975 139 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query0975
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 39 59
        17 1 17 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 16 59
        154 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 39 54
        154 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 16 54
        17 1 32 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1287 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2192_1026 :
    rowColumnCheck integerGrams directData pair2192 1026 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1026
    1026 pair_query1026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1026
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1026
      54 59 17 40 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2192.permutations pair_query1026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1026
        2192 1026 139 3 8 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1026
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 40 59
        25 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3635 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 17 59
        146 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3658 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 40 54
        146 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3970 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 17 54
        25 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3993 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2192_1072 :
    rowColumnCheck integerGrams directData pair2192 1072 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1072
    1072 pair_query1072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1072
      54 59 18 37 0
      0 0 0 0
      pair_query2192.permutations pair_query1072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1072
        2192 1072 139 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1072
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 37 59
        153 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 18 59
        18 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 37 54
        18 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 18 54
        153 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2192_1121 :
    rowColumnCheck integerGrams directData pair2192 1121 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1121
    1121 pair_query1121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1121
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1121
      54 59 19 38 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2192.permutations pair_query1121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1121
        2192 1121 139 3 8 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1121
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 38 59
        145 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 19 59
        26 3 15 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 38 54
        26 3 9 16 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3972 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 19 54
        145 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2192_1396 :
    rowColumnCheck integerGrams directData pair2192 1396 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1396
    1396 pair_query1396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1396
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1396
      54 59 25 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2192.permutations pair_query1396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1396
        2192 1396 139 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1396
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 46 59
        185 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3643 ordered_query3141
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 25 59
        50 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 46 54
        50 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3978 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 46 25 54
        185 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3999 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2192_1661 :
    rowColumnCheck integerGrams directData pair2192 1661 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1661
    1661 pair_query1661.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1661
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1661
      54 59 32 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2192.permutations pair_query1661.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1661
        2192 1661 139 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1661
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 45 59
        187 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 32 59
        48 2 23 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 45 54
        48 2 12 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 32 54
        187 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2192_2122 :
    rowColumnCheck integerGrams directData pair2192 2122 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair2122
    2122 pair_query2122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair2122
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair2122
      54 59 49 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2192.permutations pair_query2122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair2122
        2192 2122 139 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query2122
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 64 59
        138 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 49 59
        1 1 27 22 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 64 54
        1 1 32 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 49 54
        138 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2192_2192 :
    rowColumnCheck integerGrams directData pair2192 2192 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair2192
    2192 pair_query2192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair2192
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair2192
      54 59 54 59 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2192.permutations pair_query2192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair2192
        2192 2192 139 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query2192
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 59 59
        0 0 54 59 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 54 59
        139 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 59 54
        139 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4007 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 54 54
        0 0 59 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4007 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2193_0239 :
    rowColumnCheck integerGrams directData pair2193 239 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair0239
    239 pair_query0239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair0239
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair0239
      54 60 3 44 0
      0 0 0 0
      pair_query2193.permutations pair_query0239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair0239
        2193 239 131 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query0239
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 44 60
        147 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 3 60
        16 1 27 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 44 54
        16 1 13 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 3 54
        147 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2193_0976 :
    rowColumnCheck integerGrams directData pair2193 976 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair0976
    976 pair_query0976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair0976
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair0976
      54 60 16 40 0
      0 0 0 0
      pair_query2193.permutations pair_query0976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair0976
        2193 976 131 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query0976
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 40 60
        17 1 17 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 16 60
        146 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 40 54
        146 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 16 54
        17 1 33 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2193_1025 :
    rowColumnCheck integerGrams directData pair2193 1025 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1025
    1025 pair_query1025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1025
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1025
      54 60 17 39 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2193.permutations pair_query1025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1025
        2193 1025 131 3 8 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1025
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 39 60
        25 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 17 60
        154 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 39 54
        154 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4037 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 17 54
        25 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2193_1073 :
    rowColumnCheck integerGrams directData pair2193 1073 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1073
    1073 pair_query1073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1073
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1073
      54 60 18 38 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2193.permutations pair_query1073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1073
        2193 1073 131 3 8 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1073
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 38 60
        153 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3636 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 18 60
        26 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3656 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 38 54
        26 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4038 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 18 54
        153 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4058 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2193_1120 :
    rowColumnCheck integerGrams directData pair2193 1120 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1120
    1120 pair_query1120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1120
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1120
      54 60 19 37 0
      0 0 0 0
      pair_query2193.permutations pair_query1120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1120
        2193 1120 131 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1120
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 37 60
        145 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 19 60
        18 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 37 54
        18 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 19 54
        145 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2193_1437 :
    rowColumnCheck integerGrams directData pair2193 1437 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1437
    1437 pair_query1437.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1437
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1437
      54 60 26 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2193.permutations pair_query1437.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1437
        2193 1437 131 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1437
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 46 60
        177 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3644 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 26 60
        50 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 46 54
        50 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4046 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 26 54
        177 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4066 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2193_1695 :
    rowColumnCheck integerGrams directData pair2193 1695 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1695
    1695 pair_query1695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1695
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1695
      54 60 33 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2193.permutations pair_query1695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1695
        2193 1695 131 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1695
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 45 60
        179 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 33 60
        48 2 23 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 45 54
        48 2 13 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 33 54
        179 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2193_2139 :
    rowColumnCheck integerGrams directData pair2193 2139 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair2139
    2139 pair_query2139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair2139
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair2139
      54 60 50 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2193.permutations pair_query2139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair2139
        2193 2139 131 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query2139
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 64 60
        130 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3668 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 50 60
        1 1 27 23 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 64 54
        1 1 33 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 50 54
        130 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4084 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
