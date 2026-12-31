/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch008.coefficient_1426_0519
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1426_0519 :
    rowColumnCheck integerGrams directData pair1426 519 = true := by
  apply row_decoded_column integerGrams directData pair1426 pair0519
    519 pair_query0519.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1426 pair0519
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1426 pair0519
      26 35 8 19 0
      0 0 0 0
      pair_query1426.permutations pair_query0519.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1426 pair0519
        1426 519 198 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1426 pair_query0519
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 8 19 35
        230 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1750 ordered_query1308
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 8 35
        32 1 23 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0925 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 19 26
        32 1 15 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0633 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 19 8 26
        230 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2364 ordered_query0562
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1426_0576 :
    rowColumnCheck integerGrams directData pair1426 576 = true := by
  apply row_decoded_column integerGrams directData pair1426 pair0576
    576 pair_query0576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1426 pair0576
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1426 pair0576
      26 35 9 18 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1426.permutations pair_query0576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1426 pair0576
        1426 576 198 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1426 pair_query0576
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 9 18 35
        238 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1751 ordered_query1241
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 9 35
        40 2 23 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1760 ordered_query0638
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 9 18 26
        40 2 12 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2354 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 18 9 26
        238 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2363 ordered_query0629
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1426_0632 :
    rowColumnCheck integerGrams directData pair1426 632 = true := by
  apply row_decoded_column integerGrams directData pair1426 pair0632
    632 pair_query0632.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1426 pair0632
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1426 pair0632
      26 35 10 17 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1426.permutations pair_query0632.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1426 pair0632
        1426 632 198 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1426 pair_query0632
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 10 17 35
        110 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1752 ordered_query1174
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 10 35
        168 2 23 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1759 ordered_query0705
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 10 17 26
        168 2 12 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2355 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 17 10 26
        110 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2362 ordered_query0696
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1426_0687 :
    rowColumnCheck integerGrams directData pair1426 687 = true := by
  apply row_decoded_column integerGrams directData pair1426 pair0687
    687 pair_query0687.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1426 pair0687
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1426 pair0687
      26 35 11 16 0
      0 0 0 0
      pair_query1426.permutations pair_query0687.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1426 pair0687
        1426 687 198 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1426 pair_query0687
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 16 35
        102 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query1107
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 16 11 35
        160 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1758 ordered_query0772
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 11 16 26
        160 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2356 ordered_query1098
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 16 11 26
        102 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2361 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1426_0905 :
    rowColumnCheck integerGrams directData pair1426 905 = true := by
  apply row_decoded_column integerGrams directData pair1426 pair0905
    905 pair_query0905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1426 pair0905
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1426 pair0905
      26 35 15 20 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1426.permutations pair_query0905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1426 pair0905
        1426 905 198 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1426 pair_query0905
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 20 35
        98 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1757 ordered_query1375
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 20 15 35
        164 3 14 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1762 ordered_query1040
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 15 20 26
        164 3 12 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2360 ordered_query1366
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 20 15 26
        98 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2365 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1426_1426 :
    rowColumnCheck integerGrams directData pair1426 1426 = true := by
  apply row_decoded_column integerGrams directData pair1426 pair1426
    1426 pair_query1426.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1426 pair1426
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1426 pair1426
      26 35 26 35 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1426.permutations pair_query1426.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1426 pair1426
        1426 1426 198 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1426 pair_query1426
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 35 35
        0 0 26 35 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 35 26 35
        198 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1777 ordered_query1777
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 26 35 26
        198 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2371 ordered_query2371
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 26 26
        0 0 35 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2371 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1426_1503 :
    rowColumnCheck integerGrams directData pair1426 1503 = true := by
  apply row_decoded_column integerGrams directData pair1426 pair1503
    1503 pair_query1503.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1426 pair1503
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1426 pair1503
      26 35 28 33 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1426.permutations pair_query1503.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1426 pair1503
        1426 1503 198 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1426 pair_query1503
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 33 35
        196 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query2246
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 28 35
        2 1 23 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 33 26
        2 1 35 33 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2373 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 33 28 26
        196 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2378 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1427_0217 :
    rowColumnCheck integerGrams directData pair1427 217 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair0217
    217 pair_query0217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair0217
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair0217
      26 36 3 22 0
      0 0 0 0
      pair_query1427.permutations pair_query0217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair0217
        1427 217 194 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query0217
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 22 36
        34 1 13 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1745 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 22 3 36
        224 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1764 ordered_query0237
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 3 22 26
        224 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2415 ordered_query1500
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 3 26
        34 1 36 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2434 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1443 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1427_0462 :
    rowColumnCheck integerGrams directData pair1427 462 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair0462
    462 pair_query0462.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair0462
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair0462
      26 36 7 21 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1427.permutations pair_query0462.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair0462
        1427 462 194 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query0462
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 21 36
        38 2 13 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query1443
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 21 7 36
        228 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1763 ordered_query0505
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 7 21 26
        228 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2419 ordered_query1433
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 21 7 26
        38 2 27 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2433 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1427_0691 :
    rowColumnCheck integerGrams directData pair1427 691 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair0691
    691 pair_query0691.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair0691
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair0691
      26 36 11 20 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1427.permutations pair_query0691.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair0691
        1427 691 194 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query0691
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 20 36
        102 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1753 ordered_query1376
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 20 11 36
        164 3 14 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1762 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 20 26
        164 3 13 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2423 ordered_query1366
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 20 11 26
        102 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2432 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1427_0745 :
    rowColumnCheck integerGrams directData pair1427 745 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair0745
    745 pair_query0745.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair0745
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair0745
      26 36 12 19 0
      0 0 0 0
      pair_query1427.permutations pair_query0745.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair0745
        1427 745 194 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query0745
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 12 19 36
        226 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1754 ordered_query1309
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 12 36
        32 1 23 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0926 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 19 26
        32 1 16 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2424 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 19 12 26
        226 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2431 ordered_query0830
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1427_0798 :
    rowColumnCheck integerGrams directData pair1427 798 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair0798
    798 pair_query0798.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair0798
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair0798
      26 36 13 18 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1427.permutations pair_query0798.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair0798
        1427 798 194 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query0798
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 13 18 36
        234 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1755 ordered_query1242
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 13 36
        40 2 23 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1760 ordered_query0907
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 13 18 26
        40 2 13 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2425 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 18 13 26
        234 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2430 ordered_query0897
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1427_0850 :
    rowColumnCheck integerGrams directData pair1427 850 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair0850
    850 pair_query0850.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair0850
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair0850
      26 36 14 17 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1427.permutations pair_query0850.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair0850
        1427 850 194 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query0850
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 14 17 36
        106 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1756 ordered_query1175
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 14 36
        168 2 23 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1759 ordered_query0974
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 14 17 26
        168 2 13 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2426 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 17 14 26
        106 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2429 ordered_query0964
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1427_0901 :
    rowColumnCheck integerGrams directData pair1427 901 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair0901
    901 pair_query0901.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair0901
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair0901
      26 36 15 16 0
      0 0 0 0
      pair_query1427.permutations pair_query0901.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair0901
        1427 901 194 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query0901
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 16 36
        98 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1757 ordered_query1108
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 16 15 36
        160 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1758 ordered_query1041
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 15 16 26
        160 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2427 ordered_query1098
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 16 15 26
        98 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2428 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1427_1427 :
    rowColumnCheck integerGrams directData pair1427 1427 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair1427
    1427 pair_query1427.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair1427
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair1427
      26 36 26 36 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1427.permutations pair_query1427.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair1427
        1427 1427 194 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query1427
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 36 36
        0 0 26 36 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1778 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 36 26 36
        194 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1778 ordered_query1778
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 26 36 26
        194 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2438 ordered_query2438
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 26 26
        0 0 36 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2438 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1427_1541 :
    rowColumnCheck integerGrams directData pair1427 1541 = true := by
  apply row_decoded_column integerGrams directData pair1427 pair1541
    1541 pair_query1541.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1427 pair1541
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1427 pair1541
      26 36 29 33 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1427.permutations pair_query1541.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1427 pair1541
        1427 1541 194 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1427 pair_query1541
        holo_map194 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 33 36
        192 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1771 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 29 36
        2 1 23 26 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 33 26
        2 1 36 33 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2441 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 29 26
        192 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2445 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1428_0240 :
    rowColumnCheck integerGrams directData pair1428 240 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair0240
    240 pair_query0240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair0240
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair0240
      26 37 3 45 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1428.permutations pair_query0240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair0240
        1428 240 163 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query0240
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 45 37
        34 1 13 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1745 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 3 37
        129 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1787 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 45 26
        129 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 3 26
        34 1 7 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0283 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1428_1129 :
    rowColumnCheck integerGrams directData pair1428 1129 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair1129
    1129 pair_query1129.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair1129
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair1129
      26 37 19 46 0
      0 0 0 0
      pair_query1428.permutations pair_query1129.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair1129
        1428 1129 163 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query1129
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 46 37
        32 1 23 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0937 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 46 19 37
        131 3 5 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1788 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 46 26
        131 3 7 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query3108
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 19 26
        32 1 7 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0313 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1428_1305 :
    rowColumnCheck integerGrams directData pair1428 1305 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair1305
    1305 pair_query1305.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair1305
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair1305
      26 37 23 40 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1428.permutations pair_query1305.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair1305
        1428 1305 163 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query1305
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 40 37
        128 1 15 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1765 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 40 23 37
        35 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1782 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 40 26
        35 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query2706
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 23 26
        128 1 7 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0285 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1428_1347 :
    rowColumnCheck integerGrams directData pair1428 1347 = true := by
  apply row_decoded_column integerGrams directData pair1428 pair1347
    1347 pair_query1347.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1428 pair1347
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1428 pair1347
      26 37 24 39 0
      0 0 0 0
      pair_query1428.permutations pair_query1347.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1428 pair1347
        1428 1347 163 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1428 pair_query1347
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 39 37
        136 1 35 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 39 24 37
        43 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1781 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 39 26
        43 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query2639
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 24 26
        136 1 7 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0305 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
