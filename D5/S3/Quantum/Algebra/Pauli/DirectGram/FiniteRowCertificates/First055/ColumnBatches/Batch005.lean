/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First055/ColumnBatches/Batch005.coefficient_2205_2205
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2205_2205 :
    rowColumnCheck integerGrams directData pair2205 2205 = true := by
  apply row_decoded_column integerGrams directData pair2205 pair2205
    2205 pair_query2205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2205 pair2205
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2205 pair2205
      55 60 55 60 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2205.permutations pair_query2205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2205 pair2205
        2205 2205 163 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2205 pair_query2205
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 60 60
        0 0 55 60 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3745 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 55 60
        163 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3745 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 60 55
        163 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 55 55
        0 0 60 55 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4075 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2206_0303 :
    rowColumnCheck integerGrams directData pair2206 303 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair0303
    303 pair_query0303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair0303
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair0303
      55 61 4 45 0
      0 0 0 0
      pair_query2206.permutations pair_query0303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair0303
        2206 303 39 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query0303
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 45 61
        55 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 4 61
        16 1 28 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 45 55
        16 1 14 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 4 55
        55 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2206_1176 :
    rowColumnCheck integerGrams directData pair2206 1176 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair1176
    1176 pair_query1176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair1176
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair1176
      55 61 20 46 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2206.permutations pair_query1176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair1176
        2206 1176 39 3 8 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query1176
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 20 46 61
        53 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3705 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 20 61
        18 2 22 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 46 55
        18 2 14 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 20 55
        53 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4133 ordered_query1395
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2206_1306 :
    rowColumnCheck integerGrams directData pair2206 1306 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair1306
    1306 pair_query1306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair1306
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair1306
      55 61 23 41 0
      0 0 0 0
      pair_query2206.permutations pair_query1306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair1306
        2206 1306 39 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query1306
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 41 61
        17 1 18 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 23 61
        54 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3726 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 41 55
        54 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4110 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 23 55
        17 1 34 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1368 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2206_1468 :
    rowColumnCheck integerGrams directData pair2206 1468 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair1468
    1468 pair_query1468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair1468
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair1468
      55 61 27 37 0
      0 0 0 0
      pair_query2206.permutations pair_query1468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair1468
        2206 1468 39 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query1468
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 37 61
        21 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 27 61
        50 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 37 55
        50 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 27 55
        21 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2206_1513 :
    rowColumnCheck integerGrams directData pair2206 1513 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair1513
    1513 pair_query1513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair1513
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair1513
      55 61 28 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2206.permutations pair_query1513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair1513
        2206 1513 39 3 8 3 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query1513
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 43 61
        85 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 43 28 61
        114 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3728 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 43 55
        114 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4115 ordered_query2936
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 28 55
        85 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2206_1550 :
    rowColumnCheck integerGrams directData pair2206 1550 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair1550
    1550 pair_query1550.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair1550
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair1550
      55 61 29 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2206.permutations pair_query1550.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair1550
        2206 1550 39 3 8 4 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query1550
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 42 61
        81 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3714 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 42 29 61
        118 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3727 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 42 55
        118 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4116 ordered_query2869
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 29 55
        81 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2206_1727 :
    rowColumnCheck integerGrams directData pair2206 1727 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair1727
    1727 pair_query1727.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair1727
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair1727
      55 61 34 44 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2206.permutations pair_query1727.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair1727
        2206 1727 39 3 8 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query1727
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 34 44 61
        23 3 12 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3719 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 34 61
        48 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3729 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 44 55
        48 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4121 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 34 55
        23 3 16 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4131 ordered_query2333
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2206_2156 :
    rowColumnCheck integerGrams directData pair2206 2156 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair2156
    2156 pair_query2156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair2156
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair2156
      55 61 51 65 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2206.permutations pair_query2156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair2156
        2206 2156 39 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query2156
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 65 61
        38 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 51 61
        1 1 28 24 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 65 55
        1 1 34 38 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 51 55
        38 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2206_2206 :
    rowColumnCheck integerGrams directData pair2206 2206 = true := by
  apply row_decoded_column integerGrams directData pair2206 pair2206
    2206 pair_query2206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2206 pair2206
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2206 pair2206
      55 61 55 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2206.permutations pair_query2206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2206 pair2206
        2206 2206 39 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2206 pair_query2206
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 61 61
        0 0 55 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 55 61
        39 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 61 55
        39 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4142 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 55 55
        0 0 61 55 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4142 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2207_0545 :
    rowColumnCheck integerGrams directData pair2207 545 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair0545
    545 pair_query0545.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair0545
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair0545
      55 62 8 45 0
      0 0 0 0
      pair_query2207.permutations pair_query0545.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair0545
        2207 545 103 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query0545
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 8 45 62
        119 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3693 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 8 62
        16 1 28 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 45 55
        16 1 15 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 8 55
        119 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query0591
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2207_1222 :
    rowColumnCheck integerGrams directData pair2207 1222 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair1222
    1222 pair_query1222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair1222
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair1222
      55 62 21 46 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2207.permutations pair_query1222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair1222
        2207 1222 103 3 8 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query1222
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 21 46 62
        117 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3706 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 21 62
        18 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 46 55
        18 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 21 55
        117 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4200 ordered_query1462
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2207_1307 :
    rowColumnCheck integerGrams directData pair2207 1307 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair1307
    1307 pair_query1307.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair1307
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair1307
      55 62 23 42 0
      0 0 0 0
      pair_query2207.permutations pair_query1307.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair1307
        2207 1307 103 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query1307
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 42 62
        17 1 18 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0745 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 42 23 62
        118 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3727 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 42 55
        118 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query2869
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 23 55
        17 1 35 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1408 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2207_1474 :
    rowColumnCheck integerGrams directData pair2207 1474 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair1474
    1474 pair_query1474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair1474
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair1474
      55 62 27 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2207.permutations pair_query1474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair1474
        2207 1474 103 3 8 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query1474
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 43 62
        21 2 15 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3712 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 43 27 62
        114 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3728 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 43 55
        114 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4181 ordered_query2936
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 27 55
        21 2 26 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2207_1507 :
    rowColumnCheck integerGrams directData pair2207 1507 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair1507
    1507 pair_query1507.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair1507
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair1507
      55 62 28 37 0
      0 0 0 0
      pair_query2207.permutations pair_query1507.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair1507
        2207 1507 103 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query1507
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 37 62
        85 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 28 62
        50 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 37 55
        50 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 28 55
        85 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2207_1549 :
    rowColumnCheck integerGrams directData pair2207 1549 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair1549
    1549 pair_query1549.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair1549
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair1549
      55 62 29 41 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2207.permutations pair_query1549.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair1549
        2207 1549 103 3 8 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query1549
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 41 62
        81 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 29 62
        54 3 15 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3726 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 41 55
        54 3 9 16 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 29 55
        81 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2207_1759 :
    rowColumnCheck integerGrams directData pair2207 1759 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair1759
    1759 pair_query1759.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair1759
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair1759
      55 62 35 44 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2207.permutations pair_query1759.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair1759
        2207 1759 103 3 8 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query1759
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 35 44 62
        87 3 12 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3720 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 35 62
        48 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3729 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 44 55
        48 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4189 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 35 55
        87 3 16 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4198 ordered_query2400
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2207_2171 :
    rowColumnCheck integerGrams directData pair2207 2171 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair2171
    2171 pair_query2171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair2171
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair2171
      55 62 52 65 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2207.permutations pair_query2171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair2171
        2207 2171 103 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query2171
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 65 62
        102 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3737 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 52 62
        1 1 28 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 65 55
        1 1 35 38 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 52 55
        102 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2207_2207 :
    rowColumnCheck integerGrams directData pair2207 2207 = true := by
  apply row_decoded_column integerGrams directData pair2207 pair2207
    2207 pair_query2207.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2207 pair2207
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2207 pair2207
      55 62 55 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2207.permutations pair_query2207.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2207 pair2207
        2207 2207 103 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2207 pair_query2207
        holo_map103 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 62 62
        0 0 55 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 62 55 62
        103 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3747 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 62 55
        103 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query4209
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 55 55
        0 0 62 55 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4209 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2208_0771 :
    rowColumnCheck integerGrams directData pair2208 771 = true := by
  apply row_decoded_column integerGrams directData pair2208 pair0771
    771 pair_query0771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2208 pair0771
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2208 pair0771
      55 63 12 45 0
      0 0 0 0
      pair_query2208.permutations pair_query0771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2208 pair0771
        2208 771 99 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2208 pair_query0771
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 12 45 63
        115 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3697 ordered_query3078
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 12 63
        16 1 28 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 45 55
        16 1 16 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 45 12 55
        115 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4266 ordered_query0859
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
