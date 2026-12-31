/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch018
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch018.coefficient_1449_1368
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1449_1368 :
    rowColumnCheck integerGrams directData pair1449 1368 = true := by
  apply row_decoded_column integerGrams directData pair1449 pair1368
    1368 pair_query1368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1449 pair1368
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1449 pair1368
      26 58 24 60 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1449.permutations pair_query1368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1449 pair1368
        1449 1368 186 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1449 pair_query1368
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 60 58
        136 1 35 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 60 24 58
        50 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1802 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 60 26
        50 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query4046
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 24 26
        136 1 29 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1185 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1449_1407 :
    rowColumnCheck integerGrams directData pair1449 1407 = true := by
  apply row_decoded_column integerGrams directData pair1449 pair1407
    1407 pair_query1407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1449 pair1407
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1449 pair1407
      26 58 25 57 0
      0 0 0 0
      pair_query1449.permutations pair_query1407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1449 pair1407
        1449 1407 186 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1449 pair_query1407
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 57 58
        8 1 35 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 57 25 58
        178 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1799 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 57 26
        178 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3911 ordered_query3845
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 25 26
        8 1 19 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0785 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1449_1449 :
    rowColumnCheck integerGrams directData pair1449 1449 = true := by
  apply row_decoded_column integerGrams directData pair1449 pair1449
    1449 pair_query1449.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1449 pair1449
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1449 pair1449
      26 58 26 58 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1449.permutations pair_query1449.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1449 pair1449
        1449 1449 186 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1449 pair_query1449
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 58 58
        0 0 26 58 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1800 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 58 26 58
        186 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1800 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 58 26
        186 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3912 ordered_query3912
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 26 26
        0 0 58 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3912 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1449_1680 :
    rowColumnCheck integerGrams directData pair1449 1680 = true := by
  apply row_decoded_column integerGrams directData pair1449 pair1680
    1680 pair_query1680.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1449 pair1680
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1449 pair1680
      26 58 32 64 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1449.permutations pair_query1680.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1449 pair1680
        1449 1680 186 3 4 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1449 pair_query1680
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 64 58
        10 2 23 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 64 32 58
        176 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1806 ordered_query2202
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 32 64 26
        176 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3918 ordered_query4314
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 32 26
        10 2 7 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1449_1888 :
    rowColumnCheck integerGrams directData pair1449 1888 = true := by
  apply row_decoded_column integerGrams directData pair1449 pair1888
    1888 pair_query1888.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1449 pair1888
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1449 pair1888
      26 58 39 55 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1449.permutations pair_query1888.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1449 pair1888
        1449 1888 186 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1449 pair_query1888
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 39 55 58
        43 3 4 15 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1781 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 39 58
        145 2 6 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1797 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 55 26
        145 2 27 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3925 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 39 26
        43 3 16 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3941 ordered_query2639
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1449_2029 :
    rowColumnCheck integerGrams directData pair1449 2029 = true := by
  apply row_decoded_column integerGrams directData pair1449 pair2029
    2029 pair_query2029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1449 pair2029
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1449 pair2029
      26 58 45 49 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1449.permutations pair_query2029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1449 pair2029
        1449 2029 186 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1449 pair_query2029
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 49 58
        129 2 6 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1787 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 49 45 58
        59 3 4 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1791 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 49 26
        59 3 16 9 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query3309
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 45 26
        129 2 27 15 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0771 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1450_0131 :
    rowColumnCheck integerGrams directData pair1450 131 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair0131
    131 pair_query0131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair0131
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair0131
      26 59 1 65 0
      0 0 0 0
      pair_query1450.permutations pair_query0131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair0131
        1450 131 58 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query0131
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 1 65 59
        170 2 19 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1743 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 1 59
        144 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1807 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 65 26
        144 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 1 26
        170 2 7 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4018 ordered_query0093
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1450_1052 :
    rowColumnCheck integerGrams directData pair1450 1052 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair1052
    1052 pair_query1052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair1052
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair1052
      26 59 17 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1450.permutations pair_query1052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair1052
        1450 1052 58 3 4 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query1052
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 66 59
        168 2 23 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1759 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 66 17 59
        146 3 5 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1808 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 66 26
        146 3 9 13 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query4448
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 17 26
        168 2 7 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4019 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1450_1323 :
    rowColumnCheck integerGrams directData pair1450 1323 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair1323
    1323 pair_query1323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair1323
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair1323
      26 59 23 58 0
      0 0 0 0
      pair_query1450.permutations pair_query1323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair1323
        1450 1323 58 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query1323
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 58 59
        128 1 15 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 58 23 59
        186 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1800 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 58 26
        186 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3976 ordered_query3912
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 23 26
        128 1 29 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1450_1365 :
    rowColumnCheck integerGrams directData pair1450 1365 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair1365
    1365 pair_query1365.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair1365
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair1365
      26 59 24 57 0
      0 0 0 0
      pair_query1450.permutations pair_query1365.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair1365
        1450 1365 58 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query1365
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 57 59
        136 1 35 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 57 24 59
        178 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1799 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 57 26
        178 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query3845
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 24 26
        136 1 19 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0785 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1450_1410 :
    rowColumnCheck integerGrams directData pair1450 1410 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair1410
    1410 pair_query1410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair1410
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair1410
      26 59 25 60 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1450.permutations pair_query1410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair1410
        1450 1410 58 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query1410
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 60 59
        8 1 35 39 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 60 25 59
        50 2 4 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1802 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 60 26
        50 2 12 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3978 ordered_query4046
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 25 26
        8 1 29 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1185 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1450_1450 :
    rowColumnCheck integerGrams directData pair1450 1450 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair1450
    1450 pair_query1450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair1450
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair1450
      26 59 26 59 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1450.permutations pair_query1450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair1450
        1450 1450 58 3 4 4 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query1450
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 59 59
        0 0 26 59 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 59 26 59
        58 3 4 4 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1801 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 59 26
        58 3 9 9 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3979 ordered_query3979
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 26 26
        0 0 59 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3979 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1450_1645 :
    rowColumnCheck integerGrams directData pair1450 1645 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair1645
    1645 pair_query1645.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair1645
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair1645
      26 59 31 64 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1450.permutations pair_query1645.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair1645
        1450 1645 58 3 4 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query1645
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 64 59
        138 2 23 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1773 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 64 31 59
        176 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1806 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 64 26
        176 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3984 ordered_query4314
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 31 26
        138 2 7 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4017 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1450_1860 :
    rowColumnCheck integerGrams directData pair1450 1860 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair1860
    1860 pair_query1860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair1860
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair1860
      26 59 38 55 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1450.permutations pair_query1860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair1860
        1450 1860 58 3 4 8 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query1860
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 38 55 59
        171 3 4 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1780 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 38 59
        145 2 6 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 55 26
        145 2 26 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 38 26
        171 3 16 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4008 ordered_query2572
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1450_2028 :
    rowColumnCheck integerGrams directData pair1450 2028 = true := by
  apply row_decoded_column integerGrams directData pair1450 pair2028
    2028 pair_query2028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1450 pair2028
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1450 pair2028
      26 59 45 48 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1450.permutations pair_query2028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1450 pair2028
        1450 2028 58 3 4 7 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1450 pair_query2028
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 48 59
        129 2 6 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1787 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 48 45 59
        187 3 4 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1790 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 48 26
        187 3 16 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3998 ordered_query3242
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 45 26
        129 2 26 15 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4001 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0743 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1451_0065 :
    rowColumnCheck integerGrams directData pair1451 65 = true := by
  apply row_decoded_column integerGrams directData pair1451 pair0065
    65 pair_query0065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1451 pair0065
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1451 pair0065
      26 60 0 65 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1451.permutations pair_query0065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1451 pair0065
        1451 65 50 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1451 pair_query0065
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 0 65 60
        162 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1742 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 0 60
        144 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1807 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 65 26
        144 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4020 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 0 26
        162 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4085 ordered_query0026
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1451_1002 :
    rowColumnCheck integerGrams directData pair1451 1002 = true := by
  apply row_decoded_column integerGrams directData pair1451 pair1002
    1002 pair_query1002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1451 pair1002
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1451 pair1002
      26 60 16 66 0
      0 0 0 0
      pair_query1451.permutations pair_query1002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1451 pair1002
        1451 1002 50 2 4 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1451 pair_query1002
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 16 66 60
        160 2 21 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1758 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0604 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 66 16 60
        146 3 5 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1808 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 66 26
        146 3 8 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query4448
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 16 26
        160 2 7 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4086 ordered_query1098
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0220 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1451_1322 :
    rowColumnCheck integerGrams directData pair1451 1322 = true := by
  apply row_decoded_column integerGrams directData pair1451 pair1322
    1322 pair_query1322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1451 pair1322
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1451 pair1322
      26 60 23 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1451.permutations pair_query1322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1451 pair1322
        1451 1322 50 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1451 pair_query1322
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 57 60
        128 1 15 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 57 23 60
        178 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1799 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 57 26
        178 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4043 ordered_query3845
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 23 26
        128 1 19 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0765 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1451_1366 :
    rowColumnCheck integerGrams directData pair1451 1366 = true := by
  apply row_decoded_column integerGrams directData pair1451 pair1366
    1366 pair_query1366.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1451 pair1366
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1451 pair1366
      26 60 24 58 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1451.permutations pair_query1366.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1451 pair1366
        1451 1366 50 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1451 pair_query1366
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 58 60
        136 1 35 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1766 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 58 24 60
        186 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1800 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 58 26
        186 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4044 ordered_query3912
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 24 26
        136 1 39 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4078 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1585 (by decide +kernel))
  · exact scalar063_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
