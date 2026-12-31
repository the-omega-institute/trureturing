/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch012.coefficient_2018_1447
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2018_1447 :
    rowColumnCheck integerGrams directData pair2018 1447 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair1447
    1447 pair_query1447.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair1447
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair1447
      44 60 26 56 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2018.permutations pair_query1447.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair1447
        2018 1447 147 3 8 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query1447
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 26 56 60
        161 3 13 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2974 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 56 26 60
        50 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3004 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 56 44
        50 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4046 ordered_query3796
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 26 44
        161 3 16 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4076 ordered_query1786
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2018_1705 :
    rowColumnCheck integerGrams directData pair2018 1705 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair1705
    1705 pair_query1705.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair1705
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair1705
      44 60 33 55 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2018.permutations pair_query1705.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair1705
        2018 1705 147 3 8 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query1705
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 33 55 60
        163 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2981 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 55 33 60
        48 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3003 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 55 44
        48 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4053 ordered_query3729
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 33 44
        163 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4075 ordered_query2255
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2018_1924 :
    rowColumnCheck integerGrams directData pair2018 1924 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair1924
    1924 pair_query1924.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair1924
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair1924
      44 60 40 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2018.permutations pair_query1924.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair1924
        2018 1924 147 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query1924
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 64 60
        130 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2988 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 40 60
        17 1 27 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 64 44
        17 1 33 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 40 44
        130 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4084 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2018_2018 :
    rowColumnCheck integerGrams directData pair2018 2018 = true := by
  apply row_decoded_column integerGrams directData pair2018 pair2018
    2018 pair_query2018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2018 pair2018
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2018 pair2018
      44 60 44 60 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2018.permutations pair_query2018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2018 pair2018
        2018 2018 147 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2018 pair_query2018
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 60 60
        0 0 44 60 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 60 44 60
        147 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3008 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 60 44
        147 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query4064
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 44 44
        0 0 60 44 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4064 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2019_0312 :
    rowColumnCheck integerGrams directData pair2019 312 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair0312
    312 pair_query0312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair0312
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair0312
      44 61 4 54 0
      0 0 0 0
      pair_query2019.permutations pair_query0312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair0312
        2019 312 23 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query0312
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 54 61
        7 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2952 ordered_query3679
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 4 61
        16 1 37 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 54 44
        16 1 14 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 54 4 44
        7 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4141 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2019_0987 :
    rowColumnCheck integerGrams directData pair2019 987 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair0987
    987 pair_query0987.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair0987
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair0987
      44 61 16 51 0
      0 0 0 0
      pair_query2019.permutations pair_query0987.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair0987
        2019 987 23 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query0987
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 51 61
        1 1 17 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2964 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 51 16 61
        22 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2999 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 51 44
        22 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4103 ordered_query3461
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 16 44
        1 1 34 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1367 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2019_1177 :
    rowColumnCheck integerGrams directData pair2019 1177 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair1177
    1177 pair_query1177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair1177
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair1177
      44 61 20 47 0
      0 0 0 0
      pair_query2019.permutations pair_query1177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair1177
        2019 1177 23 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query1177
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 47 61
        5 2 14 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2968 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 20 61
        18 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2995 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 47 44
        18 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 20 44
        5 2 25 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2019_1229 :
    rowColumnCheck integerGrams directData pair2019 1229 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair1229
    1229 pair_query1229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair1229
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair1229
      44 61 21 53 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2019.permutations pair_query1229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair1229
        2019 1229 23 3 8 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query1229
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 21 53 61
        69 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2969 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 53 21 61
        82 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3001 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 53 44
        82 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4108 ordered_query3595
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 21 44
        69 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4140 ordered_query1451
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2019_1273 :
    rowColumnCheck integerGrams directData pair2019 1273 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair1273
    1273 pair_query1273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair1273
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair1273
      44 61 22 52 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2019.permutations pair_query1273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair1273
        2019 1273 23 3 8 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query1273
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 22 52 61
        65 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2970 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 52 22 61
        86 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3000 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 52 44
        86 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4109 ordered_query3528
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 22 44
        65 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query1518
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2019_1487 :
    rowColumnCheck integerGrams directData pair2019 1487 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair1487
    1487 pair_query1487.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair1487
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair1487
      44 61 27 56 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2019.permutations pair_query1487.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair1487
        2019 1487 23 3 8 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query1487
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 56 61
        37 3 13 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2975 ordered_query3813
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 56 27 61
        50 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3004 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 56 44
        50 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query3796
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 56 27 44
        37 3 16 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4143 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2019_1738 :
    rowColumnCheck integerGrams directData pair2019 1738 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair1738
    1738 pair_query1738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair1738
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair1738
      44 61 34 55 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2019.permutations pair_query1738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair1738
        2019 1738 23 3 8 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query1738
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 34 55 61
        39 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2982 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 55 34 61
        48 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3003 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 55 44
        48 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4121 ordered_query3729
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 34 44
        39 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4142 ordered_query2322
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2019_1950 :
    rowColumnCheck integerGrams directData pair2019 1950 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair1950
    1950 pair_query1950.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair1950
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair1950
      44 61 41 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2019.permutations pair_query1950.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair1950
        2019 1950 23 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query1950
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 64 61
        6 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2989 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 41 61
        17 1 27 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 64 44
        17 1 34 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 41 44
        6 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2019_2019 :
    rowColumnCheck integerGrams directData pair2019 2019 = true := by
  apply row_decoded_column integerGrams directData pair2019 pair2019
    2019 pair_query2019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2019 pair2019
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2019 pair2019
      44 61 44 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2019.permutations pair_query2019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2019 pair2019
        2019 2019 23 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2019 pair_query2019
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 61 61
        0 0 44 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 61 44 61
        23 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3009 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 61 44
        23 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4131 ordered_query4131
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 44 44
        0 0 61 44 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4131 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2020_0554 :
    rowColumnCheck integerGrams directData pair2020 554 = true := by
  apply row_decoded_column integerGrams directData pair2020 pair0554
    554 pair_query0554.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2020 pair0554
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2020 pair0554
      44 62 8 54 0
      0 0 0 0
      pair_query2020.permutations pair_query0554.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2020 pair0554
        2020 554 87 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2020 pair_query0554
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 8 54 62
        71 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2956 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 8 62
        16 1 37 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 54 44
        16 1 15 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 8 44
        71 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query0580
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2020_0988 :
    rowColumnCheck integerGrams directData pair2020 988 = true := by
  apply row_decoded_column integerGrams directData pair2020 pair0988
    988 pair_query0988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2020 pair0988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2020 pair0988
      44 62 16 52 0
      0 0 0 0
      pair_query2020.permutations pair_query0988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2020 pair0988
        2020 988 87 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2020 pair_query0988
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 52 62
        1 1 17 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2964 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 52 16 62
        86 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3000 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 52 44
        86 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query3528
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 16 44
        1 1 35 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1407 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2020_1183 :
    rowColumnCheck integerGrams directData pair2020 1183 = true := by
  apply row_decoded_column integerGrams directData pair2020 pair1183
    1183 pair_query1183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2020 pair1183
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2020 pair1183
      44 62 20 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2020.permutations pair_query1183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2020 pair1183
        2020 1183 87 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2020 pair_query1183
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 53 62
        5 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2968 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 53 20 62
        82 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3001 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 53 44
        82 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4174 ordered_query3595
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 20 44
        5 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2020_1223 :
    rowColumnCheck integerGrams directData pair2020 1223 = true := by
  apply row_decoded_column integerGrams directData pair2020 pair1223
    1223 pair_query1223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2020 pair1223
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2020 pair1223
      44 62 21 47 0
      0 0 0 0
      pair_query2020.permutations pair_query1223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2020 pair1223
        2020 1223 87 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2020 pair_query1223
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 21 47 62
        69 2 14 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2969 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 21 62
        18 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2995 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 47 44
        18 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 21 44
        69 2 25 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query1451
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2020_1272 :
    rowColumnCheck integerGrams directData pair2020 1272 = true := by
  apply row_decoded_column integerGrams directData pair2020 pair1272
    1272 pair_query1272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2020 pair1272
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2020 pair1272
      44 62 22 51 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2020.permutations pair_query1272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2020 pair1272
        2020 1272 87 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2020 pair_query1272
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 22 51 62
        65 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2970 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 51 22 62
        22 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2999 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 51 44
        22 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4176 ordered_query3461
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 22 44
        65 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query1518
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2020_1526 :
    rowColumnCheck integerGrams directData pair2020 1526 = true := by
  apply row_decoded_column integerGrams directData pair2020 pair1526
    1526 pair_query1526.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2020 pair1526
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2020 pair1526
      44 62 28 56 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2020.permutations pair_query1526.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2020 pair1526
        2020 1526 87 3 8 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2020 pair_query1526
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 28 56 62
        101 3 13 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2976 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 56 28 62
        50 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3004 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 56 44
        50 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query3796
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 28 44
        101 3 16 5 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query1920
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2020_1770 :
    rowColumnCheck integerGrams directData pair2020 1770 = true := by
  apply row_decoded_column integerGrams directData pair2020 pair1770
    1770 pair_query1770.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2020 pair1770
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2020 pair1770
      44 62 35 55 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2020.permutations pair_query1770.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2020 pair1770
        2020 1770 87 3 8 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2020 pair_query1770
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 35 55 62
        103 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2983 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 55 35 62
        48 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3003 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 55 44
        48 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4189 ordered_query3729
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 35 44
        103 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4209 ordered_query2389
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
