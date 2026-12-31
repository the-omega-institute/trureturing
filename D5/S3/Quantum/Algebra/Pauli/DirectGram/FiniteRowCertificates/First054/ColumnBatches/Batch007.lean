/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First054/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First054/ColumnBatches/Batch007.coefficient_2196_0979
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2196_0979 :
    rowColumnCheck integerGrams directData pair2196 979 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair0979
    979 pair_query0979.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair0979
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair0979
      54 63 16 43 0
      0 0 0 0
      pair_query2196.permutations pair_query0979.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair0979
        2196 979 67 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query0979
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 43 63
        17 1 17 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 16 63
        82 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query1135
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 16 43 54
        82 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4237 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 16 54
        17 1 36 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1447 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2196_1172 :
    rowColumnCheck integerGrams directData pair2196 1172 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1172
    1172 pair_query1172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1172
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1172
      54 63 20 42 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2196.permutations pair_query1172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1172
        2196 1172 67 3 8 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1172
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 42 63
        21 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 20 63
        86 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query1403
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 20 42 54
        86 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4241 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 20 54
        21 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2196_1217 :
    rowColumnCheck integerGrams directData pair2196 1217 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1217
    1217 pair_query1217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1217
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1217
      54 63 21 41 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2196.permutations pair_query1217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1217
        2196 1217 67 3 8 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1217
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 41 63
        85 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3639 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 21 63
        22 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3659 ordered_query1470
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 21 41 54
        22 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4242 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 21 54
        85 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4262 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2196_1258 :
    rowColumnCheck integerGrams directData pair2196 1258 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1258
    1258 pair_query1258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1258
      54 63 22 37 0
      0 0 0 0
      pair_query2196.permutations pair_query1258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1258
        2196 1258 67 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1258
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 37 63
        81 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 22 63
        18 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 37 54
        18 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 22 54
        81 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2196_1554 :
    rowColumnCheck integerGrams directData pair2196 1554 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1554
    1554 pair_query1554.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1554
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1554
      54 63 29 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2196.permutations pair_query1554.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1554
        2196 1554 67 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1554
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 46 63
        113 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3647 ordered_query3145
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 29 63
        50 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 46 54
        50 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4250 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 46 29 54
        113 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4267 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2196_1791 :
    rowColumnCheck integerGrams directData pair2196 1791 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1791
    1791 pair_query1791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1791
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1791
      54 63 36 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2196.permutations pair_query1791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1791
        2196 1791 67 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1791
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 45 63
        115 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3654 ordered_query3078
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 36 63
        48 2 23 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 45 54
        48 2 16 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 45 36 54
        115 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4266 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2196_2184 :
    rowColumnCheck integerGrams directData pair2196 2184 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair2184
    2184 pair_query2184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair2184
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair2184
      54 63 53 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2196.permutations pair_query2184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair2184
        2196 2184 67 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query2184
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 64 63
        66 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3671 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 53 63
        1 1 27 26 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 64 54
        1 1 36 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 53 54
        66 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2196_2196 :
    rowColumnCheck integerGrams directData pair2196 2196 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair2196
    2196 pair_query2196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair2196
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair2196
      54 63 54 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2196.permutations pair_query2196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair2196
        2196 2196 67 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query2196
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 63 63
        0 0 54 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 54 63
        67 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query3681
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 54 63 54
        67 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4275 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 54 54
        0 0 63 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4275 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2197_0037 :
    rowColumnCheck integerGrams directData pair2197 37 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0037
      54 64 0 37 0
      0 0 0 0
      pair_query2197.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0037
        2197 37 1 1 17 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 37 64
        19 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 0 64
        18 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 37 54
        18 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4288 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 0 54
        19 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0104 :
    rowColumnCheck integerGrams directData pair2197 104 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0104
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0104
      54 64 1 38 0
      0 0 0 0
      pair_query2197.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0104
        2197 104 1 1 17 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 38 64
        27 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3619 ordered_query2610
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 1 64
        26 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query0131
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 1 38 54
        26 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4289 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 38 1 54
        27 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4326 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0170 :
    rowColumnCheck integerGrams directData pair2197 170 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0170
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0170
      54 64 2 39 0
      0 0 0 0
      pair_query2197.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0170
        2197 170 1 1 17 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 39 64
        155 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 2 64
        154 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query0198
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 2 39 54
        154 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4290 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 2 54
        155 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4327 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0235 :
    rowColumnCheck integerGrams directData pair2197 235 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0235
      54 64 3 40 0
      0 0 0 0
      pair_query2197.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0235
        2197 235 1 1 17 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 40 64
        147 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 3 64
        146 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query0265
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 3 40 54
        146 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4291 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 3 54
        147 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0299 :
    rowColumnCheck integerGrams directData pair2197 299 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0299
      54 64 4 41 0
      0 0 0 0
      pair_query2197.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0299
        2197 299 1 1 17 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 41 64
        23 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3622 ordered_query2811
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 4 64
        22 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query0332
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 4 41 54
        22 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4292 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 41 4 54
        23 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4329 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0542 :
    rowColumnCheck integerGrams directData pair2197 542 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0542
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0542
      54 64 8 42 0
      0 0 0 0
      pair_query2197.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0542
        2197 542 1 1 17 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 42 64
        87 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3626 ordered_query2878
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 8 64
        86 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query0600
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 8 42 54
        86 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4296 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 42 8 54
        87 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4330 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0769 :
    rowColumnCheck integerGrams directData pair2197 769 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0769
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0769
      54 64 12 43 0
      0 0 0 0
      pair_query2197.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0769
        2197 769 1 1 17 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 43 64
        83 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3630 ordered_query2945
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 12 64
        82 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query0868
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 12 43 54
        82 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4300 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 43 12 54
        83 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4331 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0980 :
    rowColumnCheck integerGrams directData pair2197 980 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0980
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0980
      54 64 16 44 0
      0 0 0 0
      pair_query2197.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0980
        2197 980 1 1 17 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 44 64
        17 1 17 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 16 64
        16 1 27 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 44 54
        16 1 17 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0717 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 16 54
        17 1 37 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1487 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_1310 :
    rowColumnCheck integerGrams directData pair2197 1310 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair1310
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair1310
      54 64 23 45 0
      0 0 0 0
      pair_query2197.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair1310
        2197 1310 1 1 17 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 45 64
        49 2 19 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 23 64
        48 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 45 54
        48 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4311 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 23 54
        49 2 27 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4333 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_1591 :
    rowColumnCheck integerGrams directData pair2197 1591 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair1591
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair1591
      54 64 30 46 0
      0 0 0 0
      pair_query2197.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair1591
        2197 1591 1 1 17 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 46 64
        51 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 30 64
        50 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 46 54
        50 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 30 54
        51 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4334 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_2078 :
    rowColumnCheck integerGrams directData pair2197 2078 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2078
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2078
      54 64 47 57 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2197.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2078
        2197 2078 1 1 17 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 57 64
        2 1 18 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3665 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 47 64
        3 2 21 20 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3675 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 57 54
        3 2 25 24 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4335 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 47 54
        2 1 19 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4345 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0768 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2197_2098 :
    rowColumnCheck integerGrams directData pair2197 2098 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2098
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2098
      54 64 48 58 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2197.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2098
        2197 2098 1 1 17 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 58 64
        10 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3666 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 48 64
        11 3 15 14 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3676 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 58 54
        11 3 17 16 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4336 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 48 54
        10 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4346 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
