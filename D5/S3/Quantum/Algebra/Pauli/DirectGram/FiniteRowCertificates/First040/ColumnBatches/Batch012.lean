/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch012.coefficient_1916_1640
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1916_1640 :
    rowColumnCheck integerGrams directData pair1916 1640 = true := by
  apply row_decoded_column integerGrams directData pair1916 pair1640
    1640 pair_query1640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1916 pair1640
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1916 pair1640
      40 56 31 59 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1916.permutations pair_query1640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1916 pair1640
        1916 1640 176 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1916 pair_query1640
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 31 59 56
        169 3 10 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2711 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 59 31 56
        25 2 23 7 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2739 ordered_query2133
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 31 59 40
        25 2 16 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3783 ordered_query3993
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 31 40
        169 3 15 3 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3811 ordered_query2117
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1916_1674 :
    rowColumnCheck integerGrams directData pair1916 1674 = true := by
  apply row_decoded_column integerGrams directData pair1916 pair1674
    1674 pair_query1674.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1916 pair1674
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1916 pair1674
      40 56 32 58 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1916.permutations pair_query1674.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1916 pair1674
        1916 1674 176 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1916 pair_query1674
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 32 58 56
        41 3 10 16 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2712 ordered_query3942
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 32 56
        153 2 23 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2738 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 58 40
        153 2 16 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3784 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 58 32 40
        41 3 15 3 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3810 ordered_query2184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1916_1707 :
    rowColumnCheck integerGrams directData pair1916 1707 = true := by
  apply row_decoded_column integerGrams directData pair1916 pair1707
    1707 pair_query1707.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1916 pair1707
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1916 pair1707
      40 56 33 57 0
      0 0 0 0
      pair_query1916.permutations pair_query1707.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1916 pair1707
        1916 1707 176 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1916 pair_query1707
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 33 57 56
        33 2 13 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2713 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 57 33 56
        145 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2737 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 57 40
        145 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3785 ordered_query3859
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 33 40
        33 2 21 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query2251
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1916_1916 :
    rowColumnCheck integerGrams directData pair1916 1916 = true := by
  apply row_decoded_column integerGrams directData pair1916 pair1916
    1916 pair_query1916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1916 pair1916
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1916 pair1916
      40 56 40 56 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1916.permutations pair_query1916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1916 pair1916
        1916 1916 176 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1916 pair_query1916
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 56 56
        0 0 40 56 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 56 40 56
        176 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2736 ordered_query2736
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 40 56 40
        176 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3792 ordered_query3792
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 40 40
        0 0 56 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3792 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1916_2051 :
    rowColumnCheck integerGrams directData pair1916 2051 = true := by
  apply row_decoded_column integerGrams directData pair1916 pair2051
    2051 pair_query2051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1916 pair2051
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1916 pair2051
      40 56 46 50 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1916.permutations pair_query2051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1916 pair2051
        1916 2051 176 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1916 pair_query2051
        holo_map176 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 46 50 56
        160 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2726 ordered_query3406
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 46 56
        16 1 33 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 50 40
        16 1 29 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 50 46 40
        160 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3802 ordered_query3122
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1917_0050 :
    rowColumnCheck integerGrams directData pair1917 50 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair0050
    50 pair_query0050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair0050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair0050
      40 57 0 50 0
      0 0 0 0
      pair_query1917.permutations pair_query0050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair0050
        1917 50 145 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query0050
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 50 57
        129 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2680 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 0 57
        16 1 33 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 50 40
        16 1 10 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 0 40
        129 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_0115 :
    rowColumnCheck integerGrams directData pair1917 115 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair0115
    115 pair_query0115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair0115
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair0115
      40 57 1 49 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1917.permutations pair_query0115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair0115
        1917 115 145 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query0115
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 49 57
        137 2 19 21 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 1 57
        24 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 49 40
        24 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 1 40
        137 2 24 8 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1917_0179 :
    rowColumnCheck integerGrams directData pair1917 179 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair0179
    179 pair_query0179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair0179
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair0179
      40 57 2 48 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1917.permutations pair_query0179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair0179
        1917 179 145 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query0179
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 2 48 57
        9 2 19 21 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2682 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 2 57
        152 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 48 40
        152 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3821 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 2 40
        9 2 24 8 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3867 ordered_query0174
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1917_0242 :
    rowColumnCheck integerGrams directData pair1917 242 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair0242
    242 pair_query0242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair0242
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair0242
      40 57 3 47 0
      0 0 0 0
      pair_query1917.permutations pair_query0242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair0242
        1917 242 145 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query0242
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 47 57
        1 1 13 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 3 57
        144 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 47 40
        144 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 3 40
        1 1 30 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1203 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_0492 :
    rowColumnCheck integerGrams directData pair1917 492 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair0492
    492 pair_query0492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair0492
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair0492
      40 57 7 51 0
      0 0 0 0
      pair_query1917.permutations pair_query0492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair0492
        1917 492 145 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query0492
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 7 51 57
        5 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2687 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 7 57
        148 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2731 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 51 40
        148 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3826 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 7 40
        5 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query0509
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_0723 :
    rowColumnCheck integerGrams directData pair1917 723 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair0723
    723 pair_query0723.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair0723
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair0723
      40 57 11 52 0
      0 0 0 0
      pair_query1917.permutations pair_query0723.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair0723
        1917 723 145 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query0723
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 52 57
        69 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2691 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 52 11 57
        212 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2732 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 52 40
        212 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3830 ordered_query3524
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 11 40
        69 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_0938 :
    rowColumnCheck integerGrams directData pair1917 938 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair0938
    938 pair_query0938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair0938
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair0938
      40 57 15 53 0
      0 0 0 0
      pair_query1917.permutations pair_query0938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair0938
        1917 938 145 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query0938
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 15 53 57
        65 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2695 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 53 15 57
        208 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2733 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 53 40
        208 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query3591
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 15 40
        65 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query1045
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_1137 :
    rowColumnCheck integerGrams directData pair1917 1137 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair1137
    1137 pair_query1137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair1137
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair1137
      40 57 19 54 0
      0 0 0 0
      pair_query1917.permutations pair_query1137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair1137
        1917 1137 145 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query1137
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 19 54 57
        3 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2699 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 19 57
        146 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2734 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 54 40
        146 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3838 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 19 40
        3 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query1313
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_1446 :
    rowColumnCheck integerGrams directData pair1917 1446 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair1446
    1446 pair_query1446.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair1446
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair1446
      40 57 26 55 0
      0 0 0 0
      pair_query1917.permutations pair_query1446.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair1446
        1917 1446 145 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query1446
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 26 55 57
        35 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2706 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 55 26 57
        178 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2735 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 55 40
        178 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query3725
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 26 40
        35 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query1782
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_1706 :
    rowColumnCheck integerGrams directData pair1917 1706 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair1706
    1706 pair_query1706.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair1706
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair1706
      40 57 33 56 0
      0 0 0 0
      pair_query1917.permutations pair_query1706.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair1706
        1917 1706 145 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query1706
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 33 56 57
        33 2 13 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2713 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 56 33 57
        176 3 16 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2736 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 56 40
        176 3 7 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3852 ordered_query3792
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 33 40
        33 2 24 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2251
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_1836 :
    rowColumnCheck integerGrams directData pair1917 1836 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair1836
    1836 pair_query1836.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair1836
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair1836
      40 57 37 60 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1917.permutations pair_query1836.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair1836
        1917 1836 145 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query1836
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 60 57
        128 1 17 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 37 57
        17 1 23 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2740 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0940 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 60 40
        17 1 30 33 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 37 40
        128 1 9 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0367 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1917_1864 :
    rowColumnCheck integerGrams directData pair1917 1864 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair1864
    1864 pair_query1864.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair1864
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair1864
      40 57 38 59 0
      0 0 0 0
      pair_query1917.permutations pair_query1864.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair1864
        1917 1864 145 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query1864
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 59 57
        136 1 37 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 59 38 57
        25 2 23 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2739 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 59 40
        25 2 24 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query3993
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 38 40
        136 1 9 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0387 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_1891 :
    rowColumnCheck integerGrams directData pair1917 1891 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair1891
    1891 pair_query1891.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair1891
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair1891
      40 57 39 58 0
      0 0 0 0
      pair_query1917.permutations pair_query1891.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair1891
        1917 1891 145 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query1891
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 58 57
        8 1 37 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2719 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 39 57
        153 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2738 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 58 40
        153 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 39 40
        8 1 9 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0387 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1917_1917 :
    rowColumnCheck integerGrams directData pair1917 1917 = true := by
  apply row_decoded_column integerGrams directData pair1917 pair1917
    1917 pair_query1917.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1917 pair1917
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1917 pair1917
      40 57 40 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1917.permutations pair_query1917.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1917 pair1917
        1917 1917 145 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1917 pair_query1917
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 57 57
        0 0 40 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2720 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 57 40 57
        145 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2737 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 57 40
        145 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query3859
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 40 40
        0 0 57 40 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3859 (by decide +kernel))
  · exact scalar056_14

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
