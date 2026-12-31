/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch003.coefficient_1245_0810
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1245_0810 :
    rowColumnCheck integerGrams directData pair1245 810 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair0810
    810 pair_query0810.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair0810
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair0810
      22 24 13 30 0
      0 0 0 0
      pair_query1245.permutations pair_query0810.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair0810
        1245 810 104 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query0810
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 30 24
        10 2 13 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1487 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 13 24
        98 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 30 22
        98 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1621 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 13 22
        10 2 21 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1245_0866 :
    rowColumnCheck integerGrams directData pair1245 866 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair0866
    866 pair_query0866.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair0866
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair0866
      22 24 14 33 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1245.permutations pair_query0866.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair0866
        1245 866 104 3 7 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query0866
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 33 24
        138 2 13 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1488 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 33 14 24
        226 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1507 ordered_query0962
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 14 33 22
        226 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1622 ordered_query2233
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 14 22
        138 2 22 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1245_0917 :
    rowColumnCheck integerGrams directData pair1245 917 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair0917
    917 pair_query0917.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair0917
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair0917
      22 24 15 32 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1245.permutations pair_query0917.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair0917
        1245 917 104 3 7 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query0917
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 15 32 24
        130 2 13 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1489 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 15 24
        234 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1506 ordered_query1029
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 15 32 22
        234 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1623 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 15 22
        130 2 23 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1640 ordered_query1027
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1245_1015 :
    rowColumnCheck integerGrams directData pair1245 1015 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair1015
    1015 pair_query1015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair1015
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair1015
      22 24 17 29 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1245.permutations pair_query1015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair1015
        1245 1015 104 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query1015
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 29 24
        72 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1491 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 17 24
        32 1 36 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 29 22
        32 1 21 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0866 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 17 22
        72 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1245_1245 :
    rowColumnCheck integerGrams directData pair1245 1245 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair1245
    1245 pair_query1245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair1245
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair1245
      22 24 22 24 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1245.permutations pair_query1245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair1245
        1245 1245 104 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query1245
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 24 24
        0 0 22 24 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 24 22 24
        104 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1498 ordered_query1498
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 22 24 22
        104 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1630 ordered_query1630
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 22 22
        0 0 24 22 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1630 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1246_0167 :
    rowColumnCheck integerGrams directData pair1246 167 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair0167
    167 pair_query0167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0167
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair0167
      22 25 2 36 0
      0 0 0 0
      pair_query1246.permutations pair_query0167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair0167
        1246 167 232 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0167
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 36 25
        202 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1476 ordered_query2437
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 2 25
        34 1 26 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 36 22
        34 1 12 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1677 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 36 2 22
        202 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1711 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1246_0416 :
    rowColumnCheck integerGrams directData pair1246 416 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair0416
    416 pair_query0416.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0416
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair0416
      22 25 6 35 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1246.permutations pair_query0416.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair0416
        1246 416 232 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0416
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 35 25
        206 3 13 17 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1480 ordered_query2370
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 6 25
        38 2 23 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 35 22
        38 2 12 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1681 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 35 6 22
        206 3 14 5 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1710 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1246_0649 :
    rowColumnCheck integerGrams directData pair1246 649 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair0649
    649 pair_query0649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0649
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair0649
      22 25 10 34 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1246.permutations pair_query0649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair0649
        1246 649 232 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0649
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 34 25
        142 3 13 17 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1484 ordered_query2303
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 10 25
        102 2 23 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query0695
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 10 34 22
        102 2 12 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1685 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 34 10 22
        142 3 14 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1709 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1246_0758 :
    rowColumnCheck integerGrams directData pair1246 758 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair0758
    758 pair_query0758.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0758
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair0758
      22 25 12 32 0
      0 0 0 0
      pair_query1246.permutations pair_query0758.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair0758
        1246 758 232 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0758
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 32 25
        2 1 16 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 12 25
        234 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query0829
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 12 32 22
        234 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1687 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 12 22
        2 1 22 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0886 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1246_0813 :
    rowColumnCheck integerGrams directData pair1246 813 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair0813
    813 pair_query0813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0813
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair0813
      22 25 13 33 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1246.permutations pair_query0813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair0813
        1246 813 232 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0813
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 33 25
        10 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1487 ordered_query2236
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 33 13 25
        226 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1507 ordered_query0896
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 13 33 22
        226 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1688 ordered_query2233
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 33 13 22
        10 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1708 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1246_0863 :
    rowColumnCheck integerGrams directData pair1246 863 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair0863
    863 pair_query0863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair0863
      22 25 14 30 0
      0 0 0 0
      pair_query1246.permutations pair_query0863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair0863
        1246 863 232 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0863
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 30 25
        138 2 13 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1488 ordered_query2035
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 14 25
        98 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query0963
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 14 30 22
        98 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1689 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 30 14 22
        138 2 21 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1705 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1246_0916 :
    rowColumnCheck integerGrams directData pair1246 916 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair0916
    916 pair_query0916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair0916
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair0916
      22 25 15 31 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1246.permutations pair_query0916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair0916
        1246 916 232 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query0916
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 15 31 25
        130 2 13 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1489 ordered_query2102
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 15 25
        106 3 15 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1505 ordered_query1030
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 15 31 22
        106 3 9 16 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1690 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 31 15 22
        130 2 22 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1706 ordered_query1027
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1246_1064 :
    rowColumnCheck integerGrams directData pair1246 1064 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair1064
    1064 pair_query1064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair1064
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair1064
      22 25 18 29 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1246.permutations pair_query1064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair1064
        1246 1064 232 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query1064
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 29 25
        200 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1492 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 18 25
        32 1 36 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 29 22
        32 1 22 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0906 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 18 22
        200 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1246_1246 :
    rowColumnCheck integerGrams directData pair1246 1246 = true := by
  apply row_decoded_column integerGrams directData pair1246 pair1246
    1246 pair_query1246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1246 pair1246
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1246 pair1246
      22 25 22 25 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1246.permutations pair_query1246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1246 pair1246
        1246 1246 232 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1246 pair_query1246
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 25 25
        0 0 22 25 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 25 22 25
        232 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1499 ordered_query1499
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 22 25 22
        232 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1697 ordered_query1697
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 22 22
        0 0 25 22 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1697 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1247_0231 :
    rowColumnCheck integerGrams directData pair1247 231 = true := by
  apply row_decoded_column integerGrams directData pair1247 pair0231
    231 pair_query0231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0231
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1247 pair0231
      22 26 3 36 0
      0 0 0 0
      pair_query1247.permutations pair_query0231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1247 pair0231
        1247 231 224 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0231
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 3 36 26
        194 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1477 ordered_query2438
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 3 26
        34 1 26 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 36 22
        34 1 13 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1745 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 36 3 22
        194 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1778 ordered_query0223
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1247_0476 :
    rowColumnCheck integerGrams directData pair1247 476 = true := by
  apply row_decoded_column integerGrams directData pair1247 pair0476
    476 pair_query0476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0476
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1247 pair0476
      22 26 7 35 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1247.permutations pair_query0476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1247 pair0476
        1247 476 224 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0476
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 7 35 26
        198 3 13 17 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1481 ordered_query2371
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 7 26
        38 2 23 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 35 22
        38 2 13 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1749 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 35 7 22
        198 3 14 5 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1777 ordered_query0491
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1247_0705 :
    rowColumnCheck integerGrams directData pair1247 705 = true := by
  apply row_decoded_column integerGrams directData pair1247 pair0705
    705 pair_query0705.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0705
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1247 pair0705
      22 26 11 34 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1247.permutations pair_query0705.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1247 pair0705
        1247 705 224 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0705
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 11 34 26
        134 3 13 17 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1485 ordered_query2304
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 11 26
        102 2 23 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 34 22
        102 2 13 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 34 11 22
        134 3 14 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1776 ordered_query0759
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1247_0759 :
    rowColumnCheck integerGrams directData pair1247 759 = true := by
  apply row_decoded_column integerGrams directData pair1247 pair0759
    759 pair_query0759.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0759
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1247 pair0759
      22 26 12 33 0
      0 0 0 0
      pair_query1247.permutations pair_query0759.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1247 pair0759
        1247 759 224 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0759
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 33 26
        2 1 16 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 33 12 26
        226 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1507 ordered_query0830
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 12 33 22
        226 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1754 ordered_query2233
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 12 22
        2 1 23 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0926 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1247_0812 :
    rowColumnCheck integerGrams directData pair1247 812 = true := by
  apply row_decoded_column integerGrams directData pair1247 pair0812
    812 pair_query0812.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0812
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1247 pair0812
      22 26 13 32 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1247.permutations pair_query0812.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1247 pair0812
        1247 812 224 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0812
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 32 26
        10 2 13 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1487 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 13 26
        234 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query0897
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 13 32 22
        234 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1755 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 13 22
        10 2 23 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1247_0864 :
    rowColumnCheck integerGrams directData pair1247 864 = true := by
  apply row_decoded_column integerGrams directData pair1247 pair0864
    864 pair_query0864.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1247 pair0864
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1247 pair0864
      22 26 14 31 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1247.permutations pair_query0864.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1247 pair0864
        1247 864 224 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1247 pair_query0864
        holo_map224 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 31 26
        138 2 13 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1488 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 14 26
        106 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1505 ordered_query0964
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 14 31 22
        106 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1756 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 14 22
        138 2 23 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1773 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
