/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch005.coefficient_1202_0590
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1202_0590 :
    rowColumnCheck integerGrams directData pair1202 590 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0590
    590 pair_query0590.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0590
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0590
      21 26 9 32 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1202.permutations pair_query0590.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0590
        1202 590 228 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0590
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 32 26
        10 2 12 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 9 26
        238 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0629
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 9 32 21
        238 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1751 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 9 21
        10 2 23 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1202_0646 :
    rowColumnCheck integerGrams directData pair1202 646 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0646
    646 pair_query0646.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0646
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0646
      21 26 10 31 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1202.permutations pair_query0646.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0646
        1202 646 228 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0646
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 31 26
        138 2 12 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 10 26
        110 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0696
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 10 31 21
        110 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1752 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 10 21
        138 2 23 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1773 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1202_0701 :
    rowColumnCheck integerGrams directData pair1202 701 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0701
    701 pair_query0701.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0701
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0701
      21 26 11 30 0
      0 0 0 0
      pair_query1202.permutations pair_query0701.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0701
        1202 701 228 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0701
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 30 26
        130 2 12 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query2036
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 11 26
        102 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 30 21
        102 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 30 11 21
        130 2 21 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1772 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1202_0919 :
    rowColumnCheck integerGrams directData pair1202 919 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0919
    919 pair_query0919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0919
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0919
      21 26 15 34 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1202.permutations pair_query0919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0919
        1202 919 228 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0919
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 34 26
        134 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1422 ordered_query2304
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 15 26
        98 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 34 21
        98 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1757 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 34 15 21
        134 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1776 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1202_1111 :
    rowColumnCheck integerGrams directData pair1202 1111 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair1111
    1111 pair_query1111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair1111
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair1111
      21 26 19 28 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1202.permutations pair_query1111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair1111
        1202 1111 228 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query1111
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 28 26
        196 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 19 26
        32 1 35 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 28 21
        32 1 23 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 19 21
        196 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1202_1202 :
    rowColumnCheck integerGrams directData pair1202 1202 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair1202
    1202 pair_query1202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair1202
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair1202
      21 26 21 26 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1202.permutations pair_query1202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair1202
        1202 1202 228 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query1202
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 26 26
        0 0 21 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 21 26
        228 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query1433
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 21 26 21
        228 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1763 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 21 21
        0 0 26 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1763 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1203_0036 :
    rowColumnCheck integerGrams directData pair1203 36 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0036
    36 pair_query0036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0036
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0036
      21 27 0 36 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query1203.permutations pair_query0036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0036
        1203 36 96 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0036
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 36 27
        70 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2439
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 0 27
        38 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 36 21
        38 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1809 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 36 0 21
        70 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1845 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_1203_0293 :
    rowColumnCheck integerGrams directData pair1203 293 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0293
    293 pair_query0293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0293
      21 27 4 35 0
      0 0 0 0
      pair_query1203.permutations pair_query0293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0293
        1203 293 96 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0293
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 35 27
        66 2 18 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query2372
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 4 27
        34 1 25 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 35 21
        34 1 14 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1813 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 35 4 21
        66 2 23 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1844 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1203_0534 :
    rowColumnCheck integerGrams directData pair1203 534 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0534
    534 pair_query0534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0534
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0534
      21 27 8 34 0
      0 0 0 0
      pair_query1203.permutations pair_query0534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0534
        1203 534 96 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0534
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 34 27
        2 1 15 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 8 27
        98 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 34 21
        98 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1817 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 8 21
        2 1 24 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1843 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1203_0756 :
    rowColumnCheck integerGrams directData pair1203 756 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0756
    756 pair_query0756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0756
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0756
      21 27 12 30 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1203.permutations pair_query0756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0756
        1203 756 96 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0756
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 30 27
        6 2 18 24 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 12 27
        102 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 30 21
        102 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1821 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 12 21
        6 2 21 9 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1203_0811 :
    rowColumnCheck integerGrams directData pair1203 811 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0811
    811 pair_query0811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0811
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0811
      21 27 13 31 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query0811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0811
        1203 811 96 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0811
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 31 27
        14 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1420 ordered_query2104
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 13 27
        110 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0898
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 13 31 21
        110 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1822 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 31 13 21
        14 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1840 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_0865 :
    rowColumnCheck integerGrams directData pair1203 865 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0865
    865 pair_query0865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0865
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0865
      21 27 14 32 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query0865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0865
        1203 865 96 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0865
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 32 27
        142 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query2171
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 14 27
        238 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 32 21
        238 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1823 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 32 14 21
        142 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1841 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_0918 :
    rowColumnCheck integerGrams directData pair1203 918 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0918
    918 pair_query0918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0918
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0918
      21 27 15 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query0918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0918
        1203 918 96 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0918
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 33 27
        134 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query2238
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 15 27
        230 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query1032
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 15 33 21
        230 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1824 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 33 15 21
        134 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1842 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_0965 :
    rowColumnCheck integerGrams directData pair1203 965 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0965
    965 pair_query0965.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0965
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0965
      21 27 16 29 0
      0 0 0 0
      pair_query1203.permutations pair_query0965.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0965
        1203 965 96 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0965
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 29 27
        68 1 14 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 16 27
        36 2 26 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 29 21
        36 2 21 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 16 21
        68 1 25 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1004 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1203_1158 :
    rowColumnCheck integerGrams directData pair1203 1158 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair1158
    1158 pair_query1158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1158
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair1158
      21 27 20 28 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1203.permutations pair_query1158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair1158
        1203 1158 96 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1158
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 28 27
        64 1 24 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 20 27
        32 1 35 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 28 21
        32 1 24 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1829 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 20 21
        64 1 35 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1837 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1203_1203 :
    rowColumnCheck integerGrams directData pair1203 1203 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair1203
    1203 pair_query1203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1203
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair1203
      21 27 21 27 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1203.permutations pair_query1203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair1203
        1203 1203 96 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1203
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 27 27
        0 0 21 27 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 21 27
        96 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1434
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 21 27 21
        96 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1830 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 21 21
        0 0 27 21 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1830 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1203_1244 :
    rowColumnCheck integerGrams directData pair1203 1244 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair1244
    1244 pair_query1244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1244
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair1244
      21 27 22 23 0
      0 0 0 0
      pair_query1203.permutations pair_query1244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair1244
        1203 1244 96 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1244
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 23 27
        4 1 24 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 22 27
        100 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 23 21
        100 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1831 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 22 21
        4 1 15 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1203_1981 :
    rowColumnCheck integerGrams directData pair1203 1981 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair1981
    1981 pair_query1981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1981
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair1981
      21 27 43 46 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query1981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair1981
        1203 1981 96 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1981
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 46 27
        7 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query3109
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 43 27
        103 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query2908
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 43 46 21
        103 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1852 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 46 43 21
        7 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1855 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_2176 :
    rowColumnCheck integerGrams directData pair1203 2176 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair2176
    2176 pair_query2176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair2176
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair2176
      21 27 53 56 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query2176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair2176
        1203 2176 96 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query2176
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 56 27
        23 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1460 ordered_query3779
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 53 27
        119 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3578
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 53 56 21
        119 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1862 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 56 53 21
        23 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1865 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_2271 :
    rowColumnCheck integerGrams directData pair1203 2271 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair2271
    2271 pair_query2271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair2271
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair2271
      21 27 63 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query2271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair2271
        1203 2271 96 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query2271
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 66 27
        22 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1470 ordered_query4449
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 63 27
        118 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1473 ordered_query4248
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 63 66 21
        118 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1872 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 66 63 21
        22 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1875 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
