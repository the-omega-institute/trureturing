/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch005.coefficient_1688_1688
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1688_1688 :
    rowColumnCheck integerGrams directData pair1688 1688 = true := by
  apply row_decoded_column integerGrams directData pair1688 pair1688
    1688 pair_query1688.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1688 pair1688
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1688 pair1688
      33 38 33 38 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1688.permutations pair_query1688.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1688 pair1688
        1688 1688 169 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1688 pair_query1688
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 38 38
        0 0 33 38 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 38 33 38
        169 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2249 ordered_query2249
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 33 38 33
        169 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2579 ordered_query2579
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 33 33
        0 0 38 33 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2579 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1688_2124 :
    rowColumnCheck integerGrams directData pair1688 2124 = true := by
  apply row_decoded_column integerGrams directData pair1688 pair2124
    2124 pair_query2124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1688 pair2124
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1688 pair2124
      33 38 49 66 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1688.permutations pair_query2124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1688 pair2124
        1688 2124 169 3 4 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1688 pair_query2124
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 49 66 38
        57 3 4 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2260 ordered_query4460
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 66 49 38
        144 2 7 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2277 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 66 33
        144 2 27 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2595 ordered_query4455
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 66 49 33
        57 3 14 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2612 ordered_query3316
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1688_2215 :
    rowColumnCheck integerGrams directData pair1688 2215 = true := by
  apply row_decoded_column integerGrams directData pair1688 pair2215
    2215 pair_query2215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1688 pair2215
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1688 pair2215
      33 38 56 59 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1688.permutations pair_query2215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1688 pair2215
        1688 2215 169 3 4 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1688 pair_query2215
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 56 59 38
        145 2 7 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2267 ordered_query3991
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 59 56 38
        56 3 4 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2270 ordered_query3790
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 56 59 33
        56 3 16 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2602 ordered_query3986
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 59 56 33
        145 2 23 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2605 ordered_query3785
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1689_0112 :
    rowColumnCheck integerGrams directData pair1689 112 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair0112
    112 pair_query0112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair0112
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair0112
      33 39 1 46 0
      0 0 0 0
      pair_query1689.permutations pair_query0112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair0112
        1689 112 41 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query0112
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 46 39
        168 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query3121
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 46 1 39
        129 2 7 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2257 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 46 33
        129 2 18 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2614 ordered_query3115
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 46 1 33
        168 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2659 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1689_1031 :
    rowColumnCheck integerGrams directData pair1689 1031 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair1031
    1031 pair_query1031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair1031
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair1031
      33 39 17 45 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1689.permutations pair_query1031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair1031
        1689 1031 41 3 4 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query1031
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 45 39
        170 2 27 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2228 ordered_query3054
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 45 17 39
        131 3 6 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2256 ordered_query1178
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 17 45 33
        131 3 9 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2630 ordered_query3048
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 45 17 33
        170 2 5 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2658 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1689_1352 :
    rowColumnCheck integerGrams directData pair1689 1352 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair1352
    1352 pair_query1352.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair1352
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair1352
      33 39 24 44 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1689.permutations pair_query1352.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair1352
        1689 1352 41 3 4 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query1352
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 44 39
        138 2 27 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2235 ordered_query2987
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 44 24 39
        163 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2255 ordered_query1647
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 24 44 33
        163 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2637 ordered_query2981
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 44 24 33
        138 2 5 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2657 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1689_1583 :
    rowColumnCheck integerGrams directData pair1689 1583 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair1583
    1583 pair_query1583.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair1583
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair1583
      33 39 30 38 0
      0 0 0 0
      pair_query1689.permutations pair_query1583.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair1583
        1689 1583 41 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query1583
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 38 39
        128 1 16 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 38 30 39
        169 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2249 ordered_query2049
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 30 38 33
        169 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2643 ordered_query2579
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 30 33
        128 1 27 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2651 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1086 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1689_1618 :
    rowColumnCheck integerGrams directData pair1689 1618 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair1618
    1618 pair_query1618.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair1618
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair1618
      33 39 31 37 0
      0 0 0 0
      pair_query1689.permutations pair_query1618.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair1618
        1689 1618 41 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query1618
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 37 39
        136 1 36 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 37 31 39
        161 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2248 ordered_query2116
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 31 37 33
        161 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2644 ordered_query2512
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 31 33
        136 1 17 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2650 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1689_1656 :
    rowColumnCheck integerGrams directData pair1689 1656 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair1656
    1656 pair_query1656.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair1656
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair1656
      33 39 32 40 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1689.permutations pair_query1656.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair1656
        1689 1656 41 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query1656
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 40 39
        8 1 36 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2243 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 40 32 39
        33 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2251 ordered_query2183
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 32 40 33
        33 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2645 ordered_query2713
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 32 33
        8 1 27 26 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2653 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1106 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1689_1689 :
    rowColumnCheck integerGrams directData pair1689 1689 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair1689
    1689 pair_query1689.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair1689
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair1689
      33 39 33 39 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1689.permutations pair_query1689.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair1689
        1689 1689 41 3 4 4 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query1689
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 39 39
        0 0 33 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 39 33 39
        41 3 4 4 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2250 ordered_query2250
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 33 39 33
        41 3 9 9 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2646 ordered_query2646
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 33 33
        0 0 39 33 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2646 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1689_2106 :
    rowColumnCheck integerGrams directData pair1689 2106 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair2106
    2106 pair_query2106.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair2106
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair2106
      33 39 48 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1689.permutations pair_query2106.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair2106
        1689 2106 41 3 4 7 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query2106
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 48 66 39
        185 3 4 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2259 ordered_query4461
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 66 48 39
        144 2 7 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2277 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 66 33
        144 2 26 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query4455
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 66 48 33
        185 3 14 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2679 ordered_query3249
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1689_2214 :
    rowColumnCheck integerGrams directData pair1689 2214 = true := by
  apply row_decoded_column integerGrams directData pair1689 pair2214
    2214 pair_query2214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1689 pair2214
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1689 pair2214
      33 39 56 58 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1689.permutations pair_query2214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1689 pair2214
        1689 2214 41 3 4 8 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1689 pair_query2214
        holo_map041 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 56 58 39
        145 2 7 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2267 ordered_query3925
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 58 56 39
        184 3 4 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2269 ordered_query3791
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 56 58 33
        184 3 16 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2669 ordered_query3919
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 58 56 33
        145 2 22 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2671 ordered_query3785
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0632 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1690_0046 :
    rowColumnCheck integerGrams directData pair1690 46 = true := by
  apply row_decoded_column integerGrams directData pair1690 pair0046
    46 pair_query0046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1690 pair0046
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1690 pair0046
      33 40 0 46 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1690.permutations pair_query0046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1690 pair0046
        1690 46 33 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1690 pair_query0046
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 46 40
        160 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2211 ordered_query3122
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 46 0 40
        129 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2257 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 46 33
        129 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2680 ordered_query3115
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 46 0 33
        160 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2726 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1690_0981 :
    rowColumnCheck integerGrams directData pair1690 981 = true := by
  apply row_decoded_column integerGrams directData pair1690 pair0981
    981 pair_query0981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1690 pair0981
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1690 pair0981
      33 40 16 45 0
      0 0 0 0
      pair_query1690.permutations pair_query0981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1690 pair0981
        1690 981 33 2 4 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1690 pair_query0981
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 45 40
        162 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query3055
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 45 16 40
        131 3 6 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2256 ordered_query1112
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 16 45 33
        131 3 8 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2696 ordered_query3048
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 45 16 33
        162 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2725 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1690_1309 :
    rowColumnCheck integerGrams directData pair1690 1309 = true := by
  apply row_decoded_column integerGrams directData pair1690 pair1309
    1309 pair_query1309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1690 pair1309
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1690 pair1309
      33 40 23 44 0
      0 0 0 0
      pair_query1690.permutations pair_query1309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1690 pair1309
        1690 1309 33 2 4 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1690 pair_query1309
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 44 40
        130 2 25 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2234 ordered_query2988
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 44 23 40
        163 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2255 ordered_query1581
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 23 44 33
        163 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2703 ordered_query2981
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 44 23 33
        130 2 5 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2724 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1690_1582 :
    rowColumnCheck integerGrams directData pair1690 1582 = true := by
  apply row_decoded_column integerGrams directData pair1690 pair1582
    1582 pair_query1582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1690 pair1582
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1690 pair1582
      33 40 30 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1690.permutations pair_query1582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1690 pair1582
        1690 1582 33 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1690 pair_query1582
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 37 40
        128 1 16 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0647 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 37 30 40
        161 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2248 ordered_query2050
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 30 37 33
        161 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2710 ordered_query2512
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 30 33
        128 1 17 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0686 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1690_1619 :
    rowColumnCheck integerGrams directData pair1690 1619 = true := by
  apply row_decoded_column integerGrams directData pair1690 pair1619
    1619 pair_query1619.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1690 pair1619
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1690 pair1619
      33 40 31 38 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1690.permutations pair_query1619.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1690 pair1619
        1690 1619 33 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1690 pair_query1619
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 38 40
        136 1 36 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2242 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 38 31 40
        169 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2249 ordered_query2117
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 31 38 33
        169 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2711 ordered_query2579
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 31 33
        136 1 37 26 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2718 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1506 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1690_1655 :
    rowColumnCheck integerGrams directData pair1690 1655 = true := by
  apply row_decoded_column integerGrams directData pair1690 pair1655
    1655 pair_query1655.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1690 pair1655
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1690 pair1655
      33 40 32 39 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1690.permutations pair_query1655.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1690 pair1655
        1690 1655 33 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1690 pair_query1655
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 39 40
        8 1 36 27 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2243 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 39 32 40
        41 3 4 3 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2250 ordered_query2184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 32 39 33
        41 3 10 9 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2712 ordered_query2646
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 32 33
        8 1 37 26 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2719 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1506 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1690_1690 :
    rowColumnCheck integerGrams directData pair1690 1690 = true := by
  apply row_decoded_column integerGrams directData pair1690 pair1690
    1690 pair_query1690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1690 pair1690
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1690 pair1690
      33 40 33 40 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1690.permutations pair_query1690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1690 pair1690
        1690 1690 33 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1690 pair_query1690
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 40 40
        0 0 33 40 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 40 33 40
        33 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2251 ordered_query2251
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 33 40 33
        33 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2713 ordered_query2713
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 33 33
        0 0 40 33 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2713 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1690_1724 :
    rowColumnCheck integerGrams directData pair1690 1724 = true := by
  apply row_decoded_column integerGrams directData pair1690 pair1724
    1724 pair_query1724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1690 pair1724
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1690 pair1724
      33 40 34 41 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1690.permutations pair_query1724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1690 pair1724
        1690 1724 33 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1690 pair_query1724
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 34 41 40
        132 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2245 ordered_query2787
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 41 34 40
        165 4 1 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2252 ordered_query2318
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 34 41 33
        165 4 3 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2714 ordered_query2780
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 41 34 33
        132 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2721 ordered_query2311
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
