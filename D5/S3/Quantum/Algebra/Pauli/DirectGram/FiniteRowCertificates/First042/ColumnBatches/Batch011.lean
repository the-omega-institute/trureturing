/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch011.coefficient_1967_1772
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Entries042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1967_1772 :
    rowColumnCheck integerGrams directData pair1967 1772 = true := by
  apply row_decoded_column integerGrams directData pair1967 pair1772
    1772 pair_query1772.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1967 pair1772
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1967 pair1772
      42 56 35 57 0
      0 0 0 0
      pair_query1967.permutations pair_query1772.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1967 pair1772
        1967 1772 116 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1967 pair_query1772
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 35 57 56
        33 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2849 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 35 56
        85 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2871 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 57 42
        85 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3787 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 35 42
        33 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query2387
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1967_1807 :
    rowColumnCheck integerGrams directData pair1967 1807 = true := by
  apply row_decoded_column integerGrams directData pair1967 pair1807
    1807 pair_query1807.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1967 pair1807
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1967 pair1807
      42 56 36 61 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1967.permutations pair_query1807.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1967 pair1807
        1967 1807 116 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1967 pair_query1807
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 36 61 56
        37 3 9 16 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2850 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 36 56
        81 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2875 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 61 42
        81 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3788 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 36 42
        37 3 15 4 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3813 ordered_query2454
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1967_1967 :
    rowColumnCheck integerGrams directData pair1967 1967 = true := by
  apply row_decoded_column integerGrams directData pair1967 pair1967
    1967 pair_query1967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1967 pair1967
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1967 pair1967
      42 56 42 56 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1967.permutations pair_query1967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1967 pair1967
        1967 1967 116 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1967 pair_query1967
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 56 56
        0 0 42 56 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2870 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 56 42 56
        116 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2870 ordered_query2870
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 42 56 42
        116 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3794 ordered_query3794
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 42 42
        0 0 56 42 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3794 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1967_2053 :
    rowColumnCheck integerGrams directData pair1967 2053 = true := by
  apply row_decoded_column integerGrams directData pair1967 pair2053
    2053 pair_query2053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1967 pair2053
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1967 pair2053
      42 56 46 52 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1967.permutations pair_query2053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1967 pair2053
        1967 2053 116 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1967 pair_query2053
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 46 52 56
        100 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2860 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 46 56
        16 1 35 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 52 42
        16 1 29 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 46 42
        100 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3804 ordered_query3124
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1968_0052 :
    rowColumnCheck integerGrams directData pair1968 52 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair0052
    52 pair_query0052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair0052
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair0052
      42 57 0 52 0
      0 0 0 0
      pair_query1968.permutations pair_query0052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair0052
        1968 52 85 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query0052
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 52 57
        69 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2814 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 0 57
        16 1 35 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 52 42
        16 1 10 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 0 42
        69 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_0311 :
    rowColumnCheck integerGrams directData pair1968 311 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair0311
    311 pair_query0311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair0311
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair0311
      42 57 4 53 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1968.permutations pair_query0311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair0311
        1968 311 85 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query0311
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 53 57
        65 2 18 21 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2818 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 4 57
        20 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2867 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 53 42
        20 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3823 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 4 42
        65 2 24 9 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3872 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1968_0547 :
    rowColumnCheck integerGrams directData pair1968 547 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair0547
    547 pair_query0547.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair0547
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair0547
      42 57 8 47 0
      0 0 0 0
      pair_query1968.permutations pair_query0547.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair0547
        1968 547 85 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query0547
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 47 57
        1 1 15 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2822 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 47 8 57
        84 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2861 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 47 42
        84 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query3191
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 8 42
        1 1 30 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_0606 :
    rowColumnCheck integerGrams directData pair1968 606 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair0606
    606 pair_query0606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair0606
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair0606
      42 57 9 48 0
      0 0 0 0
      pair_query1968.permutations pair_query0606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair0606
        1968 606 85 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query0606
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 9 48 57
        9 2 12 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2823 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 48 9 57
        92 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2862 ordered_query0660
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 9 48 42
        92 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3828 ordered_query3258
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 9 42
        9 2 24 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query0645
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_0664 :
    rowColumnCheck integerGrams directData pair1968 664 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair0664
    664 pair_query0664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair0664
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair0664
      42 57 10 49 0
      0 0 0 0
      pair_query1968.permutations pair_query0664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair0664
        1968 664 85 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query0664
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 49 57
        137 2 12 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2824 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 49 10 57
        220 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2863 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 49 42
        220 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query3325
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 10 42
        137 2 24 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_0721 :
    rowColumnCheck integerGrams directData pair1968 721 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair0721
    721 pair_query0721.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair0721
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair0721
      42 57 11 50 0
      0 0 0 0
      pair_query1968.permutations pair_query0721.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair0721
        1968 721 85 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query0721
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 50 57
        129 2 12 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2825 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 50 11 57
        212 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2864 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 50 42
        212 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3830 ordered_query3392
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 11 42
        129 2 24 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_0777 :
    rowColumnCheck integerGrams directData pair1968 777 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair0777
    777 pair_query0777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair0777
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair0777
      42 57 12 51 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1968.permutations pair_query0777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair0777
        1968 777 85 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query0777
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 51 57
        5 2 18 21 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 51 12 57
        80 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2865 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 51 42
        80 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query3459
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 12 42
        5 2 24 9 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1968_1230 :
    rowColumnCheck integerGrams directData pair1968 1230 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair1230
    1230 pair_query1230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair1230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair1230
      42 57 21 54 0
      0 0 0 0
      pair_query1968.permutations pair_query1230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair1230
        1968 1230 85 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query1230
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 21 54 57
        3 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2835 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 54 21 57
        86 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2868 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 54 42
        86 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3840 ordered_query3660
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 21 42
        3 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query1449
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_1525 :
    rowColumnCheck integerGrams directData pair1968 1525 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair1525
    1525 pair_query1525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair1525
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair1525
      42 57 28 55 0
      0 0 0 0
      pair_query1968.permutations pair_query1525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair1525
        1968 1525 85 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query1525
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 28 55 57
        35 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2842 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 55 28 57
        118 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2869 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 55 42
        118 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3847 ordered_query3727
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 28 42
        35 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query1918
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_1771 :
    rowColumnCheck integerGrams directData pair1968 1771 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair1771
    1771 pair_query1771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair1771
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair1771
      42 57 35 56 0
      0 0 0 0
      pair_query1968.permutations pair_query1771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair1771
        1968 1771 85 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query1771
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 35 56 57
        33 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2849 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 56 35 57
        116 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2870 ordered_query2402
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 35 56 42
        116 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3854 ordered_query3794
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 35 42
        33 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2387
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_1838 :
    rowColumnCheck integerGrams directData pair1968 1838 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair1838
    1838 pair_query1838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair1838
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair1838
      42 57 37 62 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1968.permutations pair_query1838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair1838
        1968 1838 85 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query1838
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 62 57
        68 1 17 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 37 57
        17 1 25 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2876 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 62 42
        17 1 30 35 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 37 42
        68 1 9 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0367 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1968_1949 :
    rowColumnCheck integerGrams directData pair1968 1949 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair1949
    1949 pair_query1949.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair1949
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair1949
      42 57 41 63 0
      0 0 0 0
      pair_query1968.permutations pair_query1949.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair1949
        1968 1949 85 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query1949
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 63 57
        64 1 27 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 41 57
        21 2 22 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2877 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 63 42
        21 2 24 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 41 42
        64 1 9 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0397 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1968_1968 :
    rowColumnCheck integerGrams directData pair1968 1968 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair1968
    1968 pair_query1968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair1968
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair1968
      42 57 42 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1968.permutations pair_query1968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair1968
        1968 1968 85 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query1968
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 57 57
        0 0 42 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2856 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2871 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 42 57
        85 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2871 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 57 42
        85 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 42 42
        0 0 57 42 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3861 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1968_1996 :
    rowColumnCheck integerGrams directData pair1968 1996 = true := by
  apply row_decoded_column integerGrams directData pair1968 pair1996
    1996 pair_query1996.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1968 pair1996
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1968 pair1996
      42 57 43 61 0
      0 0 0 0
      pair_query1968.permutations pair_query1996.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1968 pair1996
        1968 1996 85 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1968 pair_query1996
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 61 57
        4 1 27 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 43 57
        81 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2875 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 61 42
        81 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 43 42
        4 1 9 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0397 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1969_0118 :
    rowColumnCheck integerGrams directData pair1969 118 = true := by
  apply row_decoded_column integerGrams directData pair1969 pair0118
    118 pair_query0118.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1969 pair0118
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1969 pair0118
      42 58 1 52 0
      0 0 0 0
      pair_query1969.permutations pair_query0118.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1969 pair0118
        1969 118 93 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1969 pair_query0118
        holo_map093 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 52 58
        77 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2815 ordered_query3542
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 1 58
        16 1 35 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 52 42
        16 1 11 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 52 1 42
        77 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3938 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
