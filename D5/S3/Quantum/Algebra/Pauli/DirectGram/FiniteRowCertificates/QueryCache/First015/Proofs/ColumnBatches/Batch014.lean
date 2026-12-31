/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch014
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch014.coefficient_0923_0765
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0923_0765 :
    rowColumnCheck integerGrams directData pair0923 765 = true := by
  apply row_decoded_column integerGrams directData pair0923 pair0765
    765 pair_query0765.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0765
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0923 pair0765
      15 38 12 39 0
      0 0 0 0
      pair_query0923.permutations pair_query0765.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0923 pair0765
        923 765 201 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0765
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 39 38
        128 1 13 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 39 12 38
        73 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1044 ordered_query0842
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 12 39 15
        73 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2558 ordered_query2628
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 12 15
        128 1 37 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1483 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0923_0820 :
    rowColumnCheck integerGrams directData pair0923 820 = true := by
  apply row_decoded_column integerGrams directData pair0923 pair0820
    820 pair_query0820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0820
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0923 pair0820
      15 38 13 40 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0923.permutations pair_query0820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0923 pair0820
        923 820 201 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0820
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 40 38
        136 1 33 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 13 38
        65 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 40 15
        65 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2559 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 13 15
        136 1 27 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1103 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0923_0870 :
    rowColumnCheck integerGrams directData pair0923 870 = true := by
  apply row_decoded_column integerGrams directData pair0923 pair0870
    870 pair_query0870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0870
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0923 pair0870
      15 38 14 37 0
      0 0 0 0
      pair_query0923.permutations pair_query0870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0923 pair0870
        923 870 201 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0870
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 37 38
        8 1 33 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 37 14 38
        193 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1042 ordered_query0976
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 14 37 15
        193 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2560 ordered_query2494
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 14 15
        8 1 17 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0923_0923 :
    rowColumnCheck integerGrams directData pair0923 923 = true := by
  apply row_decoded_column integerGrams directData pair0923 pair0923
    923 pair_query0923.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair0923
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0923 pair0923
      15 38 15 38 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0923.permutations pair_query0923.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0923 pair0923
        923 923 201 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0923 pair_query0923
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 38 38
        0 0 15 38 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 38 15 38
        201 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1043 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 38 15
        201 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query2561
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 15 15
        0 0 38 15 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2561 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0923_2121 :
    rowColumnCheck integerGrams directData pair0923 2121 = true := by
  apply row_decoded_column integerGrams directData pair0923 pair2121
    2121 pair_query2121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair2121
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0923 pair2121
      15 38 49 63 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0923.permutations pair_query2121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0923 pair2121
        923 2121 201 3 4 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0923 pair_query2121
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 49 63 38
        89 3 4 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1054 ordered_query4259
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 63 49 38
        144 2 4 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1068 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 63 15
        144 2 27 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2595 ordered_query4236
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 63 49 15
        89 3 14 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2609 ordered_query3298
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0923_2179 :
    rowColumnCheck integerGrams directData pair0923 2179 = true := by
  apply row_decoded_column integerGrams directData pair0923 pair2179
    2179 pair_query2179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0923 pair2179
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0923 pair2179
      15 38 53 59 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0923.permutations pair_query2179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0923 pair2179
        923 2179 201 3 4 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0923 pair_query2179
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 53 59 38
        145 2 4 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1058 ordered_query3991
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 59 53 38
        88 3 4 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1064 ordered_query3589
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 53 59 15
        88 3 16 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2599 ordered_query3968
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 59 53 15
        145 2 23 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2605 ordered_query3566
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0657 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0924_0109 :
    rowColumnCheck integerGrams directData pair0924 109 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair0109
    109 pair_query0109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair0109
      15 39 1 43 0
      0 0 0 0
      pair_query0924.permutations pair_query0109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair0109
        924 109 73 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0109
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 43 39
        200 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query2920
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 1 39
        129 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1048 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 43 15
        129 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2614 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 43 1 15
        200 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2656 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0924_0362 :
    rowColumnCheck integerGrams directData pair0924 362 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair0362
    362 pair_query0362.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0362
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair0362
      15 39 5 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0924.permutations pair_query0362.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair0362
        924 362 73 3 4 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0362
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 42 39
        204 2 27 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1010 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 42 5 39
        133 3 6 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1047 ordered_query0374
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 5 42 15
        133 3 9 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2618 ordered_query2829
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 5 15
        204 2 5 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2655 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0924_0599 :
    rowColumnCheck integerGrams directData pair0924 599 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair0599
    599 pair_query0599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0599
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair0599
      15 39 9 41 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0924.permutations pair_query0599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair0599
        924 599 73 3 4 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0599
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 41 39
        140 2 27 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 9 39
        197 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1046 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 41 15
        197 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2622 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 9 15
        140 2 5 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2654 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0924_0764 :
    rowColumnCheck integerGrams directData pair0924 764 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair0764
    764 pair_query0764.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0764
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair0764
      15 39 12 38 0
      0 0 0 0
      pair_query0924.permutations pair_query0764.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair0764
        924 764 73 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0764
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 38 39
        128 1 13 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 38 12 39
        201 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1043 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 38 15
        201 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query2561
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 12 15
        128 1 27 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2651 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1083 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0924_0817 :
    rowColumnCheck integerGrams directData pair0924 817 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair0817
    817 pair_query0817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0817
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair0817
      15 39 13 37 0
      0 0 0 0
      pair_query0924.permutations pair_query0817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair0817
        924 817 73 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0817
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 37 39
        136 1 33 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 37 13 39
        193 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1042 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 37 15
        193 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2626 ordered_query2494
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 13 15
        136 1 17 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2650 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0924_0873 :
    rowColumnCheck integerGrams directData pair0924 873 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair0873
    873 pair_query0873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0873
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair0873
      15 39 14 40 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0924.permutations pair_query0873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair0873
        924 873 73 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0873
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 40 39
        8 1 33 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 14 39
        65 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 40 15
        65 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 14 15
        8 1 27 23 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2653 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1103 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0924_0924 :
    rowColumnCheck integerGrams directData pair0924 924 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair0924
    924 pair_query0924.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair0924
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair0924
      15 39 15 39 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0924.permutations pair_query0924.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair0924
        924 924 73 3 4 4 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query0924
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 39 39
        0 0 15 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 39 15 39
        73 3 4 4 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1044 ordered_query1044
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 15 39 15
        73 3 9 9 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2628 ordered_query2628
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 15 15
        0 0 39 15 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2628 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0924_2103 :
    rowColumnCheck integerGrams directData pair0924 2103 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair2103
    2103 pair_query2103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair2103
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair2103
      15 39 48 63 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0924.permutations pair_query2103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair2103
        924 2103 73 3 4 7 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query2103
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 48 63 39
        217 3 4 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1053 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 63 48 39
        144 2 4 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1068 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 63 15
        144 2 26 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query4236
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 48 15
        217 3 14 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2676 ordered_query3231
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0924_2178 :
    rowColumnCheck integerGrams directData pair0924 2178 = true := by
  apply row_decoded_column integerGrams directData pair0924 pair2178
    2178 pair_query2178.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0924 pair2178
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0924 pair2178
      15 39 53 58 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0924.permutations pair_query2178.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0924 pair2178
        924 2178 73 3 4 8 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0924 pair_query2178
        holo_map073 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 53 58 39
        145 2 4 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1058 ordered_query3925
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 58 53 39
        216 3 4 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1063 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 58 15
        216 3 16 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2666 ordered_query3901
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 58 53 15
        145 2 22 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2671 ordered_query3566
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0925_0043 :
    rowColumnCheck integerGrams directData pair0925 43 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair0043
    43 pair_query0043.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0043
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair0043
      15 40 0 43 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0925.permutations pair_query0043.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair0043
        925 43 65 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0043
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 43 40
        192 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1005 ordered_query2921
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 0 40
        129 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1048 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 43 15
        129 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2680 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 43 0 15
        192 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2723 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0925_0300 :
    rowColumnCheck integerGrams directData pair0925 300 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair0300
    300 pair_query0300.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0300
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair0300
      15 40 4 42 0
      0 0 0 0
      pair_query0925.permutations pair_query0300.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair0300
        925 300 65 2 4 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0300
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 42 40
        196 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 42 4 40
        133 3 6 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1047 ordered_query0308
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 4 42 15
        133 3 8 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2684 ordered_query2829
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 4 15
        196 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2722 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0925_0541 :
    rowColumnCheck integerGrams directData pair0925 541 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair0541
    541 pair_query0541.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0541
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair0541
      15 40 8 41 0
      0 0 0 0
      pair_query0925.permutations pair_query0541.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair0541
        925 541 65 2 4 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0541
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 41 40
        132 2 25 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1013 ordered_query2787
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 8 40
        197 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1046 ordered_query0576
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 8 41 15
        197 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2688 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 41 8 15
        132 2 5 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2721 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0925_0763 :
    rowColumnCheck integerGrams directData pair0925 763 = true := by
  apply row_decoded_column integerGrams directData pair0925 pair0763
    763 pair_query0763.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0925 pair0763
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0925 pair0763
      15 40 12 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0925.permutations pair_query0763.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0925 pair0763
        925 763 65 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0925 pair_query0763
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 37 40
        128 1 13 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 37 12 40
        193 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1042 ordered_query0844
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 12 37 15
        193 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2692 ordered_query2494
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 12 15
        128 1 17 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0683 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
