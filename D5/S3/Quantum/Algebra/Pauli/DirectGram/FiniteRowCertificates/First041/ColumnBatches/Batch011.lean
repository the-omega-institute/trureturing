/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch011.coefficient_1940_1239
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Entries041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1940_1239 :
    rowColumnCheck integerGrams directData pair1940 1239 = true := by
  apply row_decoded_column integerGrams directData pair1940 pair1239
    1239 pair_query1239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1940 pair1239
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1940 pair1239
      41 54 21 63 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1940.permutations pair_query1239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1940 pair1239
        1940 1239 22 3 8 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1940 pair_query1239
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 21 63 54
        67 3 10 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2768 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 63 21 54
        85 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2810 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 63 41
        85 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3639 ordered_query4262
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 21 41
        67 3 15 3 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3681 ordered_query1448
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1940_1283 :
    rowColumnCheck integerGrams directData pair1940 1283 = true := by
  apply row_decoded_column integerGrams directData pair1940 pair1283
    1283 pair_query1283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1940 pair1283
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1940 pair1283
      41 54 22 62 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1940.permutations pair_query1283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1940 pair1283
        1940 1283 22 3 8 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1940 pair_query1283
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 22 62 54
        71 3 9 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2769 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 62 22 54
        81 2 23 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2809 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 62 41
        81 2 14 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query4195
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 22 41
        71 3 15 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3680 ordered_query1515
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1940_1497 :
    rowColumnCheck integerGrams directData pair1940 1497 = true := by
  apply row_decoded_column integerGrams directData pair1940 pair1497
    1497 pair_query1497.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1940 pair1497
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1940 pair1497
      41 54 27 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1940.permutations pair_query1497.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1940 pair1497
        1940 1497 22 3 8 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1940 pair_query1497
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 66 54
        35 2 14 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2774 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 66 27 54
        53 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2813 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 66 41
        53 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3645 ordered_query4463
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 27 41
        35 2 22 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1940_1748 :
    rowColumnCheck integerGrams directData pair1940 1748 = true := by
  apply row_decoded_column integerGrams directData pair1940 pair1748
    1748 pair_query1748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1940 pair1748
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1940 pair1748
      41 54 34 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1940.permutations pair_query1748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1940 pair1748
        1940 1748 22 3 8 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1940 pair_query1748
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 65 54
        33 2 14 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2781 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 65 34 54
        55 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2812 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 65 41
        55 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3652 ordered_query4396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 34 41
        33 2 23 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3683 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1940_1940 :
    rowColumnCheck integerGrams directData pair1940 1940 = true := by
  apply row_decoded_column integerGrams directData pair1940 pair1940
    1940 pair_query1940.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1940 pair1940
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1940 pair1940
      41 54 41 54 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1940.permutations pair_query1940.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1940 pair1940
        1940 1940 22 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1940 pair_query1940
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 54 54
        0 0 41 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 54 41 54
        22 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2801 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 54 41
        22 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query3659
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 41 41
        0 0 54 41 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3659 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1940_2009 :
    rowColumnCheck integerGrams directData pair1940 2009 = true := by
  apply row_decoded_column integerGrams directData pair1940 pair2009
    2009 pair_query2009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1940 pair2009
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1940 pair2009
      41 54 44 51 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1940.permutations pair_query2009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1940 pair2009
        1940 2009 22 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1940 pair_query2009
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 44 51 54
        6 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2791 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 44 54
        16 1 34 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2798 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 51 41
        16 1 27 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 44 41
        6 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3669 ordered_query2989
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1941_0323 :
    rowColumnCheck integerGrams directData pair1941 323 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair0323
    323 pair_query0323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair0323
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair0323
      41 55 4 65 0
      0 0 0 0
      pair_query1941.permutations pair_query0323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair0323
        1941 323 54 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query0323
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 65 55
        1 1 14 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2751 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 65 4 55
        55 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2812 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 65 41
        55 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query4396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 4 41
        1 1 28 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1124 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1941_1196 :
    rowColumnCheck integerGrams directData pair1941 1196 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair1196
    1196 pair_query1196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair1196
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair1196
      41 55 20 66 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1941.permutations pair_query1196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair1196
        1941 1196 54 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query1196
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 66 55
        3 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2767 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 66 20 55
        53 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2813 ordered_query1395
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 20 66 41
        53 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3705 ordered_query4463
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 20 41
        3 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3751 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1941_1326 :
    rowColumnCheck integerGrams directData pair1941 1326 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair1326
    1326 pair_query1326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair1326
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair1326
      41 55 23 61 0
      0 0 0 0
      pair_query1941.permutations pair_query1326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair1326
        1941 1326 54 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query1326
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 23 61 55
        39 3 8 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2770 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 61 23 55
        17 1 24 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2808 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0968 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 61 41
        17 1 18 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query4128
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 23 41
        39 3 15 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query1582
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1941_1488 :
    rowColumnCheck integerGrams directData pair1941 1488 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair1488
    1488 pair_query1488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair1488
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair1488
      41 55 27 57 0
      0 0 0 0
      pair_query1941.permutations pair_query1488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair1488
        1941 1488 54 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query1488
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 57 55
        35 2 14 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2774 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 57 27 55
        21 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2804 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 57 41
        21 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query3860
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 27 41
        35 2 21 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1941_1533 :
    rowColumnCheck integerGrams directData pair1941 1533 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair1533
    1533 pair_query1533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair1533
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair1533
      41 55 28 63 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1941.permutations pair_query1533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair1533
        1941 1533 54 3 8 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query1533
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 28 63 55
        99 3 10 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2775 ordered_query4276
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 63 28 55
        85 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2810 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 63 41
        85 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3713 ordered_query4262
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 63 28 41
        99 3 15 3 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3748 ordered_query1917
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1941_1570 :
    rowColumnCheck integerGrams directData pair1941 1570 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair1570
    1570 pair_query1570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair1570
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair1570
      41 55 29 62 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1941.permutations pair_query1570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair1570
        1941 1570 54 3 8 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query1570
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 29 62 55
        103 3 9 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2776 ordered_query4209
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 62 29 55
        81 2 23 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2809 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 62 41
        81 2 15 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query4195
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 62 29 41
        103 3 15 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3747 ordered_query1984
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1941_1747 :
    rowColumnCheck integerGrams directData pair1941 1747 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair1747
    1747 pair_query1747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair1747
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair1747
      41 55 34 64 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1941.permutations pair_query1747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair1747
        1941 1747 54 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query1747
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 64 55
        33 2 14 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2781 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 64 34 55
        23 3 14 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2811 ordered_query2333
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 34 64 41
        23 3 12 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3719 ordered_query4329
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 34 41
        33 2 22 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1941_1941 :
    rowColumnCheck integerGrams directData pair1941 1941 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair1941
    1941 pair_query1941.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair1941
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair1941
      41 55 41 55 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1941.permutations pair_query1941.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair1941
        1941 1941 54 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query1941
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 55 55
        0 0 41 55 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2802 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 55 41 55
        54 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2802 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 55 41
        54 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3726 ordered_query3726
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 41 41
        0 0 55 41 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3726 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1941_2031 :
    rowColumnCheck integerGrams directData pair1941 2031 = true := by
  apply row_decoded_column integerGrams directData pair1941 pair2031
    2031 pair_query2031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1941 pair2031
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1941 pair2031
      41 55 45 51 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1941.permutations pair_query2031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1941 pair2031
        1941 2031 54 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1941 pair_query2031
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 45 51 55
        38 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2792 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 45 55
        16 1 34 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2798 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 51 41
        16 1 28 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 45 41
        38 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query3056
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1942_0324 :
    rowColumnCheck integerGrams directData pair1942 324 = true := by
  apply row_decoded_column integerGrams directData pair1942 pair0324
    324 pair_query0324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1942 pair0324
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1942 pair0324
      41 56 4 66 0
      0 0 0 0
      pair_query1942.permutations pair_query0324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1942 pair0324
        1942 324 52 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1942 pair_query0324
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 66 56
        1 1 14 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2751 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 66 4 56
        53 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2813 ordered_query0324
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 4 66 41
        53 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3756 ordered_query4463
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 4 41
        1 1 29 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1942_1195 :
    rowColumnCheck integerGrams directData pair1942 1195 = true := by
  apply row_decoded_column integerGrams directData pair1942 pair1195
    1195 pair_query1195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1942 pair1195
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1942 pair1195
      41 56 20 65 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1942.permutations pair_query1195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1942 pair1195
        1942 1195 52 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1942 pair_query1195
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 65 56
        3 2 14 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2767 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 65 20 56
        55 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2812 ordered_query1396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 20 65 41
        55 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3772 ordered_query4396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 20 41
        3 2 23 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1942_1495 :
    rowColumnCheck integerGrams directData pair1942 1495 = true := by
  apply row_decoded_column integerGrams directData pair1942 pair1495
    1495 pair_query1495.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1942 pair1495
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1942 pair1495
      41 56 27 64 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1942.permutations pair_query1495.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1942 pair1495
        1942 1495 52 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1942 pair_query1495
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 64 56
        35 2 14 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2774 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 64 27 56
        23 3 14 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2811 ordered_query1865
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 27 64 41
        23 3 13 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3779 ordered_query4329
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 27 41
        35 2 23 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3816 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1942_1606 :
    rowColumnCheck integerGrams directData pair1942 1606 = true := by
  apply row_decoded_column integerGrams directData pair1942 pair1606
    1606 pair_query1606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1942 pair1606
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1942 pair1606
      41 56 30 61 0
      0 0 0 0
      pair_query1942.permutations pair_query1606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1942 pair1606
        1942 1606 52 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1942 pair_query1606
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 30 61 56
        37 3 8 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2777 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 61 30 56
        17 1 24 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2808 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0969 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 61 41
        17 1 19 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3782 ordered_query4128
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0794 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 30 41
        37 3 15 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3813 ordered_query2051
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1942_1740 :
    rowColumnCheck integerGrams directData pair1942 1740 = true := by
  apply row_decoded_column integerGrams directData pair1942 pair1740
    1740 pair_query1740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1942 pair1740
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1942 pair1740
      41 56 34 57 0
      0 0 0 0
      pair_query1942.permutations pair_query1740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1942 pair1740
        1942 1740 52 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1942 pair_query1740
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 57 56
        33 2 14 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2781 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 57 34 56
        21 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2804 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 57 41
        21 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3786 ordered_query3860
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 34 41
        33 2 21 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
