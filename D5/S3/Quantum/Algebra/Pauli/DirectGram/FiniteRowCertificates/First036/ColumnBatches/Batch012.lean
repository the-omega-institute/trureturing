/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First036/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First036/ColumnBatches/Batch012.coefficient_1808_1495
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1808_1495 :
    rowColumnCheck integerGrams directData pair1808 1495 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair1495
    1495 pair_query1495.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair1495
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair1495
      36 62 27 64 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1808.permutations pair_query1495.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair1495
        1808 1495 52 3 4 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query1495
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 27 64 62
        70 2 27 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2439 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 64 27 62
        114 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2476 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 64 36
        114 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query4324
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 27 36
        70 2 7 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query1845
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1808_1606 :
    rowColumnCheck integerGrams directData pair1808 1606 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair1606
    1606 pair_query1606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair1606
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair1606
      36 62 30 61 0
      0 0 0 0
      pair_query1808.permutations pair_query1606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair1606
        1808 1606 52 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query1606
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 61 62
        64 1 16 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2442 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 61 30 62
        116 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2473 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 61 36
        116 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query4123
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 30 36
        64 1 29 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1166 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1808_1740 :
    rowColumnCheck integerGrams directData pair1808 1740 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair1740
    1740 pair_query1740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair1740
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair1740
      36 62 34 57 0
      0 0 0 0
      pair_query1808.permutations pair_query1740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair1740
        1808 1740 52 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query1740
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 57 62
        68 1 36 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2446 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 57 34 62
        112 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2469 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 57 36
        112 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4188 ordered_query3855
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 34 36
        68 1 19 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0786 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1808_1778 :
    rowColumnCheck integerGrams directData pair1808 1778 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair1778
    1778 pair_query1778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair1778
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair1778
      36 62 35 63 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1808.permutations pair_query1778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair1778
        1808 1778 52 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query1778
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 63 62
        4 1 36 39 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2447 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 63 35 62
        48 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2475 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 63 36
        48 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query4257
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 35 36
        4 1 29 26 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1186 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1808_1808 :
    rowColumnCheck integerGrams directData pair1808 1808 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair1808
    1808 pair_query1808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair1808
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair1808
      36 62 36 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1808.permutations pair_query1808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair1808
        1808 1808 52 3 4 4 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query1808
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 62 62
        0 0 36 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 62 36 62
        52 3 4 4 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2474 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 62 36
        52 3 9 9 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4190 ordered_query4190
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 36 36
        0 0 62 36 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4190 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1808_1942 :
    rowColumnCheck integerGrams directData pair1808 1942 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair1942
    1942 pair_query1942.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair1942
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair1942
      36 62 41 56 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1808.permutations pair_query1942.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair1942
        1808 1942 52 3 4 8 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query1942
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 41 56 62
        101 3 4 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2453 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 56 41 62
        81 2 7 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2468 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 56 36
        81 2 26 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query3788
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 41 36
        101 3 16 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query2783
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1808_2052 :
    rowColumnCheck integerGrams directData pair1808 2052 = true := by
  apply row_decoded_column integerGrams directData pair1808 pair2052
    2052 pair_query2052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1808 pair2052
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1808 pair2052
      36 62 46 51 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1808.permutations pair_query2052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1808 pair2052
        1808 2052 52 3 4 7 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1808 pair_query2052
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 46 51 62
        65 2 7 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2458 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 51 46 62
        117 3 4 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2463 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 51 36
        117 3 16 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4200 ordered_query3453
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 46 36
        65 2 26 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query3118
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1809_0066 :
    rowColumnCheck integerGrams directData pair1809 66 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair0066
    66 pair_query0066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair0066
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair0066
      36 63 0 66 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1809.permutations pair_query0066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair0066
        1809 66 48 2 7 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query0066
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 0 66 63
        96 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2412 ordered_query4485
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 66 0 63
        80 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2478 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 66 36
        80 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4221 ordered_query4458
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 66 0 36
        96 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4287 ordered_query0036
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1809_1001 :
    rowColumnCheck integerGrams directData pair1809 1001 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1001
    1001 pair_query1001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1001
      36 63 16 65 0
      0 0 0 0
      pair_query1809.permutations pair_query1001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1001
        1809 1001 48 2 7 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1001
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 16 65 63
        98 2 25 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2428 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 65 16 63
        82 3 6 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2477 ordered_query1135
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 16 65 36
        82 3 8 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4237 ordered_query4391
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 16 36
        98 2 7 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4286 ordered_query1108
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1809_1329 :
    rowColumnCheck integerGrams directData pair1809 1329 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1329
    1329 pair_query1329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1329
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1329
      36 63 23 64 0
      0 0 0 0
      pair_query1809.permutations pair_query1329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1329
        1809 1329 48 2 7 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1329
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 64 63
        66 2 25 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2435 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 64 23 63
        114 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2476 ordered_query1604
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 23 64 36
        114 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4244 ordered_query4324
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 23 36
        66 2 7 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1809_1602 :
    rowColumnCheck integerGrams directData pair1809 1602 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1602
    1602 pair_query1602.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1602
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1602
      36 63 30 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1809.permutations pair_query1602.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1602
        1809 1602 48 2 7 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1602
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 57 63
        64 1 16 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2442 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 57 30 63
        112 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2469 ordered_query2073
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 30 57 36
        112 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4251 ordered_query3855
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 30 36
        64 1 19 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0766 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1809_1639 :
    rowColumnCheck integerGrams directData pair1809 1639 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1639
    1639 pair_query1639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1639
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1639
      36 63 31 58 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1809.permutations pair_query1639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1639
        1809 1639 48 2 7 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1639
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 31 58 63
        72 2 13 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2443 ordered_query3949
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 58 31 63
        120 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2470 ordered_query2140
        First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 31 58 36
        120 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4252 ordered_query3922
        First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 58 31 36
        72 2 16 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4279 ordered_query2113
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0452 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1809_1675 :
    rowColumnCheck integerGrams directData pair1809 1675 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1675
    1675 pair_query1675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1675
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1675
      36 63 32 59 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1809.permutations pair_query1675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1675
        1809 1675 48 2 7 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1675
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 32 59 63
        200 2 13 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2444 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 59 32 63
        248 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2471 ordered_query2207
        First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 32 59 36
        248 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4253 ordered_query3989
        First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 32 36
        200 2 16 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4280 ordered_query2180
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0452 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1809_1710 :
    rowColumnCheck integerGrams directData pair1809 1710 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1710
    1710 pair_query1710.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1710
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1710
      36 63 33 60 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1809.permutations pair_query1710.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1710
        1809 1710 48 2 7 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1710
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 60 63
        192 2 13 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2445 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 60 33 63
        240 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2472 ordered_query2274
        First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 33 60 36
        240 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4254 ordered_query4056
        First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 33 36
        192 2 16 4 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4281 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0452 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1809_1744 :
    rowColumnCheck integerGrams directData pair1809 1744 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1744
    1744 pair_query1744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1744
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1744
      36 63 34 61 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1809.permutations pair_query1744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1744
        1809 1744 48 2 7 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1744
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 61 63
        68 1 36 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2446 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 61 34 63
        116 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2473 ordered_query2341
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 34 61 36
        116 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4255 ordered_query4123
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 34 36
        68 1 39 26 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4282 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1586 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1809_1777 :
    rowColumnCheck integerGrams directData pair1809 1777 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1777
    1777 pair_query1777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1777
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1777
      36 63 35 62 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1809.permutations pair_query1777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1777
        1809 1777 48 2 7 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1777
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 62 63
        4 1 36 29 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2447 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 62 35 63
        52 3 4 3 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2474 ordered_query2408
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 35 62 36
        52 3 10 9 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4256 ordered_query4190
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 35 36
        4 1 39 26 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4283 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1586 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1809_1809 :
    rowColumnCheck integerGrams directData pair1809 1809 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1809
    1809 pair_query1809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1809
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1809
      36 63 36 63 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1809.permutations pair_query1809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1809
        1809 1809 48 2 7 7 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1809
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 63 63
        0 0 36 63 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 63 36 63
        48 2 7 7 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2475 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 63 36
        48 2 16 16 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query4257
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 36 36
        0 0 63 36 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4257 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1809_1832 :
    rowColumnCheck integerGrams directData pair1809 1832 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair1832
    1832 pair_query1832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair1832
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair1832
      36 63 37 56 0
      0 0 0 0
      pair_query1809.permutations pair_query1832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair1832
        1809 1832 48 2 7 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query1832
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 37 56 63
        97 3 2 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2449 ordered_query3815
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 56 37 63
        81 2 7 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2468 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 56 36
        81 2 25 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query3788
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 56 37 36
        97 3 16 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4277 ordered_query2515
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1809_2013 :
    rowColumnCheck integerGrams directData pair1809 2013 = true := by
  apply row_decoded_column integerGrams directData pair1809 pair2013
    2013 pair_query2013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1809 pair2013
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1809 pair2013
      36 63 44 55 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1809.permutations pair_query2013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1809 pair2013
        1809 2013 48 2 7 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1809 pair_query2013
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 44 55 63
        99 3 6 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2456 ordered_query3748
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 55 44 63
        83 3 6 15 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2467 ordered_query3011
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 44 55 36
        83 3 16 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4265 ordered_query3721
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 55 44 36
        99 3 16 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4276 ordered_query2984
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
