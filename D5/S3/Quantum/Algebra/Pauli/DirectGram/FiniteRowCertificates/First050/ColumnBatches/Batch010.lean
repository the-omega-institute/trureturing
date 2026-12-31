/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch010.coefficient_2137_0708
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2137_0708 :
    rowColumnCheck integerGrams directData pair2137 708 = true := by
  apply row_decoded_column integerGrams directData pair2137 pair0708
    708 pair_query0708.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2137 pair0708
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2137 pair0708
      50 62 11 37 0
      0 0 0 0
      pair_query2137.permutations pair_query0708.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2137 pair0708
        2137 708 197 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2137 pair_query0708
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 37 62
        85 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3361 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 11 62
        144 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 37 50
        144 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 11 50
        85 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2137_0926 :
    rowColumnCheck integerGrams directData pair2137 926 = true := by
  apply row_decoded_column integerGrams directData pair2137 pair0926
    926 pair_query0926.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2137 pair0926
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2137 pair0926
      50 62 15 41 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2137.permutations pair_query0926.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2137 pair0926
        2137 926 197 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2137 pair_query0926
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 41 62
        81 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3365 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 41 15 62
        148 3 14 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3391 ordered_query1067
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 15 41 50
        148 3 12 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4169 ordered_query2797
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 15 50
        81 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2137_2137 :
    rowColumnCheck integerGrams directData pair2137 2137 = true := by
  apply row_decoded_column integerGrams directData pair2137 pair2137
    2137 pair_query2137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2137 pair2137
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2137 pair2137
      50 62 50 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2137.permutations pair_query2137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2137 pair2137
        2137 2137 197 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2137 pair_query2137
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 62 62
        0 0 50 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 62 50 62
        197 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3412 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 62 50
        197 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query4204
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 50 50
        0 0 62 50 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4204 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2137_2166 :
    rowColumnCheck integerGrams directData pair2137 2166 = true := by
  apply row_decoded_column integerGrams directData pair2137 pair2166
    2166 pair_query2166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2137 pair2166
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2137 pair2166
      50 62 52 60 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2137.permutations pair_query2166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2137 pair2166
        2137 2166 197 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2137 pair_query2166
        holo_map197 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 60 62
        196 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3402 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 52 62
        1 1 23 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 60 50
        1 1 35 33 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 52 50
        196 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4214 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2138_0238 :
    rowColumnCheck integerGrams directData pair2138 238 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair0238
    238 pair_query0238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair0238
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair0238
      50 63 3 43 0
      0 0 0 0
      pair_query2138.permutations pair_query0238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair0238
        2138 238 193 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query0238
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 43 63
        17 1 13 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 43 3 63
        208 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3393 ordered_query0264
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 3 43 50
        208 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4224 ordered_query2931
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 3 50
        17 1 36 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1443 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2138_0483 :
    rowColumnCheck integerGrams directData pair2138 483 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair0483
    483 pair_query0483.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair0483
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair0483
      50 63 7 42 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2138.permutations pair_query0483.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair0483
        2138 483 193 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query0483
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 42 63
        21 2 13 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3357 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 42 7 63
        212 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3392 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 42 50
        212 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4228 ordered_query2864
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 7 50
        21 2 27 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2138_0712 :
    rowColumnCheck integerGrams directData pair2138 712 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair0712
    712 pair_query0712.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair0712
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair0712
      50 63 11 41 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2138.permutations pair_query0712.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair0712
        2138 712 193 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query0712
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 41 63
        85 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3361 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 41 11 63
        148 3 14 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3391 ordered_query0800
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 11 41 50
        148 3 13 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4232 ordered_query2797
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 11 50
        85 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4262 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2138_0766 :
    rowColumnCheck integerGrams directData pair2138 766 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair0766
    766 pair_query0766.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair0766
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair0766
      50 63 12 40 0
      0 0 0 0
      pair_query2138.permutations pair_query0766.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair0766
        2138 766 193 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query0766
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 12 40 63
        209 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3362 ordered_query2743
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 12 63
        16 1 23 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0926 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 40 50
        16 1 16 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 40 12 50
        209 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4261 ordered_query0854
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2138_0819 :
    rowColumnCheck integerGrams directData pair2138 819 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair0819
    819 pair_query0819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair0819
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair0819
      50 63 13 39 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2138.permutations pair_query0819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair0819
        2138 819 193 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query0819
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 13 39 63
        217 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3363 ordered_query2676
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 13 63
        24 2 23 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3389 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 39 50
        24 2 13 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4234 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 39 13 50
        217 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4260 ordered_query0921
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2138_0871 :
    rowColumnCheck integerGrams directData pair2138 871 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair0871
    871 pair_query0871.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair0871
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair0871
      50 63 14 38 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2138.permutations pair_query0871.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair0871
        2138 871 193 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query0871
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 14 38 63
        89 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3364 ordered_query2609
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 14 63
        152 2 23 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 38 50
        152 2 13 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 38 14 50
        89 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4259 ordered_query0988
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2138_0922 :
    rowColumnCheck integerGrams directData pair2138 922 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair0922
    922 pair_query0922.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair0922
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair0922
      50 63 15 37 0
      0 0 0 0
      pair_query2138.permutations pair_query0922.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair0922
        2138 922 193 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query0922
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 37 63
        81 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3365 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 15 63
        144 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 37 50
        144 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 15 50
        81 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2138_2138 :
    rowColumnCheck integerGrams directData pair2138 2138 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair2138
    2138 pair_query2138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair2138
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair2138
      50 63 50 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2138.permutations pair_query2138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair2138
        2138 2138 193 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query2138
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 63 63
        0 0 50 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 63 50 63
        193 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3413 ordered_query3413
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 50 63 50
        193 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4271 ordered_query4271
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 50 50
        0 0 63 50 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4271 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2138_2180 :
    rowColumnCheck integerGrams directData pair2138 2180 = true := by
  apply row_decoded_column integerGrams directData pair2138 pair2180
    2180 pair_query2180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2138 pair2180
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2138 pair2180
      50 63 53 60 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2138.permutations pair_query2180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2138 pair2180
        2138 2180 193 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2138 pair_query2180
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 60 63
        192 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3403 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 53 63
        1 1 23 26 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 60 50
        1 1 36 33 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 53 50
        192 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2139_0239 :
    rowColumnCheck integerGrams directData pair2139 239 = true := by
  apply row_decoded_column integerGrams directData pair2139 pair0239
    239 pair_query0239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2139 pair0239
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2139 pair0239
      50 64 3 44 0
      0 0 0 0
      pair_query2139.permutations pair_query0239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2139 pair0239
        2139 239 131 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2139 pair_query0239
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 44 64
        17 1 13 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 44 3 64
        146 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3394 ordered_query0265
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 3 44 50
        146 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4291 ordered_query2998
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 3 50
        17 1 37 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1483 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2139_0976 :
    rowColumnCheck integerGrams directData pair2139 976 = true := by
  apply row_decoded_column integerGrams directData pair2139 pair0976
    976 pair_query0976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2139 pair0976
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2139 pair0976
      50 64 16 40 0
      0 0 0 0
      pair_query2139.permutations pair_query0976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2139 pair0976
        2139 976 131 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2139 pair_query0976
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 40 64
        147 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3366 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 16 64
        16 1 23 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0927 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 40 50
        16 1 17 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 16 50
        147 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2139_1025 :
    rowColumnCheck integerGrams directData pair2139 1025 = true := by
  apply row_decoded_column integerGrams directData pair2139 pair1025
    1025 pair_query1025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2139 pair1025
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2139 pair1025
      50 64 17 39 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2139.permutations pair_query1025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2139 pair1025
        2139 1025 131 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2139 pair_query1025
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 17 39 64
        155 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3367 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 17 64
        24 2 23 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3389 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 39 50
        24 2 14 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4305 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 17 50
        155 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4327 ordered_query1189
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2139_1073 :
    rowColumnCheck integerGrams directData pair2139 1073 = true := by
  apply row_decoded_column integerGrams directData pair2139 pair1073
    1073 pair_query1073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2139 pair1073
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2139 pair1073
      50 64 18 38 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2139.permutations pair_query1073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2139 pair1073
        2139 1073 131 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2139 pair_query1073
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 18 38 64
        27 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3368 ordered_query2610
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 18 64
        152 2 23 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 38 50
        152 2 14 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4306 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 38 18 50
        27 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4326 ordered_query1256
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2139_1120 :
    rowColumnCheck integerGrams directData pair2139 1120 = true := by
  apply row_decoded_column integerGrams directData pair2139 pair1120
    1120 pair_query1120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2139 pair1120
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2139 pair1120
      50 64 19 37 0
      0 0 0 0
      pair_query2139.permutations pair_query1120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2139 pair1120
        2139 1120 131 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2139 pair_query1120
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 37 64
        19 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 19 64
        144 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 37 50
        144 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4307 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 19 50
        19 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2139_1437 :
    rowColumnCheck integerGrams directData pair2139 1437 = true := by
  apply row_decoded_column integerGrams directData pair2139 pair1437
    1437 pair_query1437.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2139 pair1437
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2139 pair1437
      50 64 26 46 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2139.permutations pair_query1437.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2139 pair1437
        2139 1437 131 3 7 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2139 pair_query1437
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 46 64
        51 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3376 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 26 64
        176 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3396 ordered_query1806
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 26 46 50
        176 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4314 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 26 50
        51 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4334 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2139_1695 :
    rowColumnCheck integerGrams directData pair2139 1695 = true := by
  apply row_decoded_column integerGrams directData pair2139 pair1695
    1695 pair_query1695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2139 pair1695
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2139 pair1695
      50 64 33 45 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2139.permutations pair_query1695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2139 pair1695
        2139 1695 131 3 7 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2139 pair_query1695
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 45 64
        49 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3383 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 33 64
        178 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3395 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 45 50
        178 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4321 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 33 50
        49 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4333 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
