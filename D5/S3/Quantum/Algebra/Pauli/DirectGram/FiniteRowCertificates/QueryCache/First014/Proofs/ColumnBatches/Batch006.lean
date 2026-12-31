/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch006.coefficient_0854_0637
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0854_0637 :
    rowColumnCheck integerGrams directData pair0854 637 = true := by
  apply row_decoded_column integerGrams directData pair0854 pair0637
    637 pair_query0637.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0854 pair0637
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0854 pair0637
      14 21 10 22 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0854.permutations pair_query0637.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0854 pair0637
        854 637 142 3 6 5 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0854 pair_query0637
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 22 21
        4 1 32 34 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0948 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 22 10 21
        138 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0960 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 22 14
        138 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1488
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 10 14
        4 1 24 22 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0982 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0854_0854 :
    rowColumnCheck integerGrams directData pair0854 854 = true := by
  apply row_decoded_column integerGrams directData pair0854 pair0854
    854 pair_query0854.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0854 pair0854
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0854 pair0854
      14 21 14 21 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0854.permutations pair_query0854.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0854 pair0854
        854 854 142 3 6 6 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0854 pair_query0854
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 21 21
        0 0 14 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0959 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 21 14 21
        142 3 6 6 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0959 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 21 14
        142 3 12 12 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1421
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 14 14
        0 0 21 14 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1421 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0854_1384 :
    rowColumnCheck integerGrams directData pair0854 1384 = true := by
  apply row_decoded_column integerGrams directData pair0854 pair1384
    1384 pair_query1384.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0854 pair1384
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0854 pair1384
      14 21 25 34 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0854.permutations pair_query1384.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0854 pair1384
        854 1384 142 3 6 7 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0854 pair_query1384
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 25 34 21
        98 2 3 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0963 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 34 25 21
        236 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0972 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 34 14
        236 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1432 ordered_query2292
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 25 14
        98 2 22 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1689
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0854_1463 :
    rowColumnCheck integerGrams directData pair0854 1463 = true := by
  apply row_decoded_column integerGrams directData pair0854 pair1463
    1463 pair_query1463.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0854 pair1463
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0854 pair1463
      14 21 27 32 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0854.permutations pair_query1463.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0854 pair1463
        854 1463 142 3 6 8 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0854 pair_query1463
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 27 32 21
        238 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0965 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 32 27 21
        96 2 3 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0970 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 32 14
        96 2 26 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query2158
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 27 14
        238 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query1823
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0855_0018 :
    rowColumnCheck integerGrams directData pair0855 18 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair0018
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair0018
      14 22 0 18 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0855.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair0018
        855 18 138 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 18 22
        200 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0938 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 18 0 22
        66 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0956 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 18 14
        66 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1474 ordered_query1220
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 0 14
        200 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1492 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0855_0085 :
    rowColumnCheck integerGrams directData pair0855 85 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair0085
    85 pair_query0085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair0085
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair0085
      14 22 1 19 0
      0 0 0 0
      pair_query0855.permutations pair_query0085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair0085
        855 85 138 2 4 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query0085
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 1 19 22
        192 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0939 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 19 1 22
        74 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0957 ordered_query0089
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 1 19 14
        74 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1475 ordered_query1287
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 1 14
        192 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1493 ordered_query0081
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0855_0147 :
    rowColumnCheck integerGrams directData pair0855 147 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair0147
    147 pair_query0147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair0147
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair0147
      14 22 2 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0855.permutations pair_query0147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair0147
        855 147 138 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query0147
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 16 22
        64 1 12 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0940 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 16 2 22
        202 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0954 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 16 14
        202 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1476 ordered_query1086
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 2 14
        64 1 14 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0562 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0855_0212 :
    rowColumnCheck integerGrams directData pair0855 212 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair0212
    212 pair_query0212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair0212
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair0212
      14 22 3 17 0
      0 0 0 0
      pair_query0855.permutations pair_query0212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair0212
        855 212 138 2 4 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query0212
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 17 22
        72 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 17 3 22
        194 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0955 ordered_query0223
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 3 17 14
        194 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1477 ordered_query1153
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 3 14
        72 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1491 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0855_0401 :
    rowColumnCheck integerGrams directData pair0855 401 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair0401
    401 pair_query0401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair0401
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair0401
      14 22 6 20 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0855.permutations pair_query0401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair0401
        855 401 138 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query0401
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 20 22
        68 1 32 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0944 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 20 6 22
        206 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0958 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 20 14
        206 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1480 ordered_query1354
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 6 14
        68 1 34 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1494 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1382 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0855_0636 :
    rowColumnCheck integerGrams directData pair0855 636 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair0636
    636 pair_query0636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair0636
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair0636
      14 22 10 21 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0855.permutations pair_query0636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair0636
        855 636 138 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query0636
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 21 22
        4 1 32 24 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0948 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 21 10 22
        142 3 6 5 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0959 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 21 14
        142 3 13 12 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1484 ordered_query1421
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 10 14
        4 1 34 22 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1495 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1382 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0855_0855 :
    rowColumnCheck integerGrams directData pair0855 855 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair0855
    855 pair_query0855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair0855
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair0855
      14 22 14 22 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0855.permutations pair_query0855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair0855
        855 855 138 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query0855
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 22 22
        0 0 14 22 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0960 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 22 14 22
        138 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0960 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 22 14
        138 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1488 ordered_query1488
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 14 14
        0 0 22 14 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1488 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0855_1297 :
    rowColumnCheck integerGrams directData pair0855 1297 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair1297
    1297 pair_query1297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair1297
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair1297
      14 22 23 32 0
      0 0 0 0
      pair_query0855.permutations pair_query1297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair1297
        855 1297 138 2 4 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query1297
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 23 32 22
        234 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0961 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 32 23 22
        96 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0970 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 32 14
        96 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query2158
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 23 14
        234 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query1555
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0855_1341 :
    rowColumnCheck integerGrams directData pair0855 1341 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair1341
    1341 pair_query1341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair1341
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair1341
      14 22 24 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0855.permutations pair_query1341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair1341
        855 1341 138 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query1341
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 24 33 22
        226 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0962 ordered_query2233
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 33 24 22
        104 3 3 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0971 ordered_query1630
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 24 33 14
        104 3 17 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1498 ordered_query2225
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 33 24 14
        226 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1507 ordered_query1622
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0855_1380 :
    rowColumnCheck integerGrams directData pair0855 1380 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair1380
    1380 pair_query1380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair1380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair1380
      14 22 25 30 0
      0 0 0 0
      pair_query0855.permutations pair_query1380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair1380
        855 1380 138 2 4 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query1380
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 25 30 22
        98 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0963 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 30 25 22
        232 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0968 ordered_query1697
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 25 30 14
        232 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1499 ordered_query2024
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 25 14
        98 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query1689
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0855_1422 :
    rowColumnCheck integerGrams directData pair0855 1422 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair1422
    1422 pair_query1422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair1422
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair1422
      14 22 26 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0855.permutations pair_query1422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair1422
        855 1422 138 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query1422
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 26 31 22
        106 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0964 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 31 26 22
        224 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0969 ordered_query1764
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 26 31 14
        224 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1500 ordered_query2091
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 26 14
        106 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1505 ordered_query1756
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0855_1877 :
    rowColumnCheck integerGrams directData pair0855 1877 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair1877
    1877 pair_query1877.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair1877
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair1877
      14 22 39 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0855.permutations pair_query1877.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair1877
        855 1877 138 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query1877
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 39 44 22
        65 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0977 ordered_query2970
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 44 39 22
        203 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0982 ordered_query2635
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 39 44 14
        203 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1513 ordered_query2962
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 44 39 14
        65 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1518 ordered_query2627
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0855_2112 :
    rowColumnCheck integerGrams directData pair0855 2112 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair2112
    2112 pair_query2112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair2112
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair2112
      14 22 49 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0855.permutations pair_query2112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair2112
        855 2112 138 2 4 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query2112
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 49 54 22
        81 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0987 ordered_query3640
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 54 49 22
        219 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0992 ordered_query3305
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 49 54 14
        219 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1523 ordered_query3632
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 54 49 14
        81 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1528 ordered_query3297
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0855_2247 :
    rowColumnCheck integerGrams directData pair0855 2247 = true := by
  apply row_decoded_column integerGrams directData pair0855 pair2247
    2247 pair_query2247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0855 pair2247
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0855 pair2247
      14 22 59 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0855.permutations pair_query2247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0855 pair2247
        855 2247 138 2 4 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0855 pair_query2247
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 59 64 22
        80 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0997 ordered_query4310
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 64 59 22
        218 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1002 ordered_query3975
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 59 64 14
        218 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1533 ordered_query4302
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 64 59 14
        80 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1538 ordered_query3967
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0856_0160 :
    rowColumnCheck integerGrams directData pair0856 160 = true := by
  apply row_decoded_column integerGrams directData pair0856 pair0160
    160 pair_query0160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0856 pair0160
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0856 pair0160
      14 23 2 29 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0856.permutations pair_query0160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0856 pair0160
        856 160 234 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0856 pair_query0160
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 29 23
        64 1 12 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0940 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 29 2 23
        170 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0967 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 29 14
        170 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query1957
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 2 14
        64 1 5 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0202 (by decide +kernel))
  · exact scalar036_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
