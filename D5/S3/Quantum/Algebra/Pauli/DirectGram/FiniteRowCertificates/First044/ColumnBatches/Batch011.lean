/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch011.coefficient_2016_1085
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Entries044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2016_1085 :
    rowColumnCheck integerGrams directData pair2016 1085 = true := by
  apply row_decoded_column integerGrams directData pair2016 pair1085
    1085 pair_query1085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2016 pair1085
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2016 pair1085
      44 58 18 50 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2016.permutations pair_query1085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2016 pair1085
        2016 1085 27 3 8 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2016 pair_query1085
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 50 58
        137 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2966 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 50 18 58
        146 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2998 ordered_query1264
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 18 50 44
        146 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3904 ordered_query3394
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 18 44
        137 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3936 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2016_1132 :
    rowColumnCheck integerGrams directData pair2016 1132 = true := by
  apply row_decoded_column integerGrams directData pair2016 pair1132
    1132 pair_query1132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2016 pair1132
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2016 pair1132
      44 58 19 49 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2016.permutations pair_query1132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2016 pair1132
        2016 1132 27 3 8 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2016 pair_query1132
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 49 58
        129 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2967 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 49 19 58
        154 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2997 ordered_query1331
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 19 49 44
        154 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3905 ordered_query3327
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 19 44
        129 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2016_1364 :
    rowColumnCheck integerGrams directData pair2016 1364 = true := by
  apply row_decoded_column integerGrams directData pair2016 pair1364
    1364 pair_query1364.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2016 pair1364
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2016 pair1364
      44 58 24 56 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2016.permutations pair_query1364.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2016 pair1364
        2016 1364 27 3 8 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2016 pair_query1364
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 24 56 58
        41 3 13 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2972 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 56 24 58
        50 2 26 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3004 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 56 44
        50 2 11 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3796
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 24 44
        41 3 16 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3942 ordered_query1652
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2016_1636 :
    rowColumnCheck integerGrams directData pair2016 1636 = true := by
  apply row_decoded_column integerGrams directData pair2016 pair1636
    1636 pair_query1636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2016 pair1636
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2016 pair1636
      44 58 31 55 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2016.permutations pair_query1636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2016 pair1636
        2016 1636 27 3 8 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2016 pair_query1636
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 31 55 58
        43 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2979 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 55 31 58
        48 2 27 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3003 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 55 44
        48 2 11 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3917 ordered_query3729
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 31 44
        43 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3941 ordered_query2121
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2016_1869 :
    rowColumnCheck integerGrams directData pair2016 1869 = true := by
  apply row_decoded_column integerGrams directData pair2016 pair1869
    1869 pair_query1869.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2016 pair1869
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2016 pair1869
      44 58 38 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2016.permutations pair_query1869.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2016 pair1869
        2016 1869 27 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2016 pair_query1869
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 38 64 58
        10 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2986 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 38 58
        17 1 27 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 64 44
        17 1 31 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 38 44
        10 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query2590
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2016_2016 :
    rowColumnCheck integerGrams directData pair2016 2016 = true := by
  apply row_decoded_column integerGrams directData pair2016 pair2016
    2016 pair_query2016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2016 pair2016
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2016 pair2016
      44 58 44 58 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2016.permutations pair_query2016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2016 pair2016
        2016 2016 27 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2016 pair_query2016
        holo_map027 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 58 58
        0 0 44 58 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 58 44 58
        27 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3006 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 58 44
        27 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3930 ordered_query3930
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 44 44
        0 0 58 44 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3930 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2017_0185 :
    rowColumnCheck integerGrams directData pair2017 185 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair0185
    185 pair_query0185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair0185
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair0185
      44 59 2 54 0
      0 0 0 0
      pair_query2017.permutations pair_query0185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair0185
        2017 185 155 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query0185
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 2 54 59
        139 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2950 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 2 59
        16 1 37 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 54 44
        16 1 12 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 2 44
        139 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4007 ordered_query0178
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2017_0985 :
    rowColumnCheck integerGrams directData pair2017 985 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair0985
    985 pair_query0985.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair0985
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair0985
      44 59 16 49 0
      0 0 0 0
      pair_query2017.permutations pair_query0985.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair0985
        2017 985 155 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query0985
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 49 59
        1 1 17 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2964 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 49 16 59
        154 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2997 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 49 44
        154 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query3327
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 16 44
        1 1 32 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1287 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2017_1036 :
    rowColumnCheck integerGrams directData pair2017 1036 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair1036
    1036 pair_query1036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair1036
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair1036
      44 59 17 50 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2017.permutations pair_query1036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair1036
        2017 1036 155 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query1036
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 17 50 59
        9 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2965 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 50 17 59
        146 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2998 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 50 44
        146 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query3394
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 17 44
        9 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query1183
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2017_1082 :
    rowColumnCheck integerGrams directData pair2017 1082 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair1082
    1082 pair_query1082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair1082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair1082
      44 59 18 47 0
      0 0 0 0
      pair_query2017.permutations pair_query1082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair1082
        2017 1082 155 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query1082
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 47 59
        137 2 14 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2966 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 18 59
        18 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2995 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 47 44
        18 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 18 44
        137 2 25 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2017_1131 :
    rowColumnCheck integerGrams directData pair2017 1131 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair1131
    1131 pair_query1131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair1131
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair1131
      44 59 19 48 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2017.permutations pair_query1131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair1131
        2017 1131 155 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query1131
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 48 59
        129 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2967 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 48 19 59
        26 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2996 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 48 44
        26 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3972 ordered_query3260
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 19 44
        129 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4001 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2017_1406 :
    rowColumnCheck integerGrams directData pair2017 1406 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair1406
    1406 pair_query1406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair1406
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair1406
      44 59 25 56 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2017.permutations pair_query1406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair1406
        2017 1406 155 3 8 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query1406
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 25 56 59
        169 3 13 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2973 ordered_query3811
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 56 25 59
        50 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3004 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 56 44
        50 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3978 ordered_query3796
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 56 25 44
        169 3 16 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4009 ordered_query1719
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2017_1671 :
    rowColumnCheck integerGrams directData pair2017 1671 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair1671
    1671 pair_query1671.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair1671
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair1671
      44 59 32 55 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2017.permutations pair_query1671.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair1671
        2017 1671 155 3 8 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query1671
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 32 55 59
        171 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2980 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 55 32 59
        48 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3003 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 55 44
        48 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3985 ordered_query3729
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 32 44
        171 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4008 ordered_query2188
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2017_1897 :
    rowColumnCheck integerGrams directData pair2017 1897 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair1897
    1897 pair_query1897.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair1897
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair1897
      44 59 39 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2017.permutations pair_query1897.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair1897
        2017 1897 155 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query1897
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 64 59
        138 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2987 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 39 59
        17 1 27 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 64 44
        17 1 32 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 39 44
        138 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2017_2017 :
    rowColumnCheck integerGrams directData pair2017 2017 = true := by
  apply row_decoded_column integerGrams directData pair2017 pair2017
    2017 pair_query2017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2017 pair2017
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2017 pair2017
      44 59 44 59 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2017.permutations pair_query2017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2017 pair2017
        2017 2017 155 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2017 pair_query2017
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 59 59
        0 0 44 59 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 59 44 59
        155 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3007 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 59 44
        155 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3997 ordered_query3997
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 44 44
        0 0 59 44 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3997 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2018_0249 :
    rowColumnCheck integerGrams directData pair2018 249 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair0249
    249 pair_query0249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair0249
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair0249
      44 60 3 54 0
      0 0 0 0
      pair_query2018.permutations pair_query0249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair0249
        2018 249 147 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query0249
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 3 54 60
        131 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2951 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 3 60
        16 1 37 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 54 44
        16 1 13 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 3 44
        131 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query0245
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2018_0986 :
    rowColumnCheck integerGrams directData pair2018 986 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair0986
    986 pair_query0986.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair0986
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair0986
      44 60 16 50 0
      0 0 0 0
      pair_query2018.permutations pair_query0986.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair0986
        2018 986 147 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query0986
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 50 60
        1 1 17 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2964 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 50 16 60
        146 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2998 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 50 44
        146 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query3394
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 16 44
        1 1 33 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2018_1035 :
    rowColumnCheck integerGrams directData pair2018 1035 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair1035
    1035 pair_query1035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair1035
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair1035
      44 60 17 49 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2018.permutations pair_query1035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair1035
        2018 1035 147 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query1035
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 17 49 60
        9 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2965 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 49 17 60
        154 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2997 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 49 44
        154 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4037 ordered_query3327
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 17 44
        9 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4069 ordered_query1183
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2018_1083 :
    rowColumnCheck integerGrams directData pair2018 1083 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair1083
    1083 pair_query1083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair1083
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair1083
      44 60 18 48 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2018.permutations pair_query1083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair1083
        2018 1083 147 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query1083
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 48 60
        137 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2966 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 48 18 60
        26 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2996 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 48 44
        26 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4038 ordered_query3260
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 18 44
        137 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2018_1130 :
    rowColumnCheck integerGrams directData pair2018 1130 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair1130
    1130 pair_query1130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair1130
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair1130
      44 60 19 47 0
      0 0 0 0
      pair_query2018.permutations pair_query1130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair1130
        2018 1130 147 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query1130
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 47 60
        129 2 14 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2967 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 19 60
        18 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2995 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 47 44
        18 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 19 44
        129 2 25 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
