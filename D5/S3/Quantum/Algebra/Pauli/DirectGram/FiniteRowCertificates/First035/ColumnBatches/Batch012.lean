/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/ColumnBatches/Batch012.coefficient_1772_1807
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Pairs035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Pairs035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1772_1807 :
    rowColumnCheck integerGrams directData pair1772 1807 = true := by
  apply row_decoded_column integerGrams directData pair1772 pair1807
    1807 pair_query1807.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1772 pair1807
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1772 pair1807
      35 57 36 61 0
      0 0 0 0
      pair_query1772.permutations pair_query1807.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1772 pair1807
        1772 1807 116 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1772 pair_query1807
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 61 57
        4 1 26 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2381 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 61 36 57
        112 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2406 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 61 35
        112 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3855 ordered_query4122
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 36 35
        4 1 9 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0396 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1772_1967 :
    rowColumnCheck integerGrams directData pair1772 1967 = true := by
  apply row_decoded_column integerGrams directData pair1772 pair1967
    1967 pair_query1967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1772 pair1967
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1772 pair1967
      35 57 42 56 0
      0 0 0 0
      pair_query1772.permutations pair_query1967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1772 pair1967
        1772 1967 116 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1772 pair_query1967
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 42 56 57
        33 2 6 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2387 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 56 42 57
        85 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2401 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 56 35
        85 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query3787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 42 35
        33 2 24 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2849
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1772_2053 :
    rowColumnCheck integerGrams directData pair1772 2053 = true := by
  apply row_decoded_column integerGrams directData pair1772 pair2053
    2053 pair_query2053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1772 pair2053
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1772 pair2053
      35 57 46 52 0
      0 0 0 0
      pair_query1772.permutations pair_query2053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1772 pair2053
        1772 2053 116 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1772 pair_query2053
        holo_map116 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 46 52 57
        69 2 7 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2391 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 52 46 57
        49 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2397 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 52 35
        49 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3519
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 46 35
        69 2 24 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query3117
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1773_0624 :
    rowColumnCheck integerGrams directData pair1773 624 = true := by
  apply row_decoded_column integerGrams directData pair1773 pair0624
    624 pair_query0624.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1773 pair0624
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1773 pair0624
      35 58 9 66 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1773.permutations pair_query0624.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1773 pair0624
        1773 624 124 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1773 pair_query0624
        holo_map124 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 9 66 58
        40 2 12 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2354 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 66 9 58
        84 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2411 ordered_query0661
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 9 66 35
        84 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3895 ordered_query4457
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 9 35
        40 2 7 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3952 ordered_query0638
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0199 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1773_1643 :
    rowColumnCheck integerGrams directData pair1773 1643 = true := by
  apply row_decoded_column integerGrams directData pair1773 pair1643
    1643 pair_query1643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1773 pair1643
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1773 pair1643
      35 58 31 62 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1773.permutations pair_query1643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1773 pair1643
        1773 1643 124 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1773 pair_query1643
        holo_map124 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 62 58
        76 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2376 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 62 31 58
        48 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2407 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 62 35
        48 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query4189
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 31 35
        76 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3948 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1773_1773 :
    rowColumnCheck integerGrams directData pair1773 1773 = true := by
  apply row_decoded_column integerGrams directData pair1773 pair1773
    1773 pair_query1773.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1773 pair1773
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1773 pair1773
      35 58 35 58 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1773.permutations pair_query1773.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1773 pair1773
        1773 1773 124 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1773 pair_query1773
        holo_map124 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 58 58
        0 0 35 58 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 58 35 58
        124 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2403 ordered_query2403
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 35 58 35
        124 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3921 ordered_query3921
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 35 35
        0 0 58 35 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3921 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1774_0681 :
    rowColumnCheck integerGrams directData pair1774 681 = true := by
  apply row_decoded_column integerGrams directData pair1774 pair0681
    681 pair_query0681.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1774 pair0681
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1774 pair0681
      35 59 10 66 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1774.permutations pair_query0681.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1774 pair0681
        1774 681 252 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1774 pair_query0681
        holo_map252 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 10 66 59
        168 2 12 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2355 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 66 10 59
        84 2 7 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2411 ordered_query0729
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 10 66 35
        84 2 12 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3963 ordered_query4457
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 10 35
        168 2 7 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4019 ordered_query0705
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0199 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1774_1678 :
    rowColumnCheck integerGrams directData pair1774 1678 = true := by
  apply row_decoded_column integerGrams directData pair1774 pair1678
    1678 pair_query1678.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1774 pair1678
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1774 pair1678
      35 59 32 62 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1774.permutations pair_query1678.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1774 pair1678
        1774 1678 252 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1774 pair_query1678
        holo_map252 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 32 62 59
        204 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2377 ordered_query4213
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 62 32 59
        48 2 6 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2407 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 62 35
        48 2 12 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query4189
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 62 32 35
        204 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4015 ordered_query2179
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1774_1774 :
    rowColumnCheck integerGrams directData pair1774 1774 = true := by
  apply row_decoded_column integerGrams directData pair1774 pair1774
    1774 pair_query1774.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1774 pair1774
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1774 pair1774
      35 59 35 59 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1774.permutations pair_query1774.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1774 pair1774
        1774 1774 252 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1774 pair_query1774
        holo_map252 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 59 59
        0 0 35 59 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 59 35 59
        252 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2404 ordered_query2404
        First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 35 59 35
        252 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3988 ordered_query3988
        First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 35 35
        0 0 59 35 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3988 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1775_0737 :
    rowColumnCheck integerGrams directData pair1775 737 = true := by
  apply row_decoded_column integerGrams directData pair1775 pair0737
    737 pair_query0737.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1775 pair0737
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1775 pair0737
      35 60 11 66 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1775.permutations pair_query0737.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1775 pair0737
        1775 737 244 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1775 pair_query0737
        holo_map244 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 11 66 60
        160 2 12 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2356 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 66 11 60
        84 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2411 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 66 35
        84 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4031 ordered_query4457
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 11 35
        160 2 7 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4086 ordered_query0772
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0199 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1775_1712 :
    rowColumnCheck integerGrams directData pair1775 1712 = true := by
  apply row_decoded_column integerGrams directData pair1775 pair1712
    1712 pair_query1712.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1775 pair1712
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1775 pair1712
      35 60 33 62 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1775.permutations pair_query1712.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1775 pair1712
        1775 1712 244 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1775 pair_query1712
        holo_map244 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 33 62 60
        196 2 13 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2378 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 62 33 60
        48 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2407 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 62 35
        48 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query4189
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 33 35
        196 2 7 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4082 ordered_query2246
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0200 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1775_1775 :
    rowColumnCheck integerGrams directData pair1775 1775 = true := by
  apply row_decoded_column integerGrams directData pair1775 pair1775
    1775 pair_query1775.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1775 pair1775
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1775 pair1775
      35 60 35 60 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1775.permutations pair_query1775.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1775 pair1775
        1775 1775 244 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1775 pair_query1775
        holo_map244 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 60 60
        0 0 35 60 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 60 35 60
        244 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2405 ordered_query2405
        First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 35 60 35
        244 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4055 ordered_query4055
        First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 35 35
        0 0 60 35 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4055 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1776_0792 :
    rowColumnCheck integerGrams directData pair1776 792 = true := by
  apply row_decoded_column integerGrams directData pair1776 pair0792
    792 pair_query0792.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1776 pair0792
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1776 pair0792
      35 61 12 66 0
      0 0 0 0
      pair_query1776.permutations pair_query0792.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1776 pair0792
        1776 792 112 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1776 pair_query0792
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 66 61
        36 2 18 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 66 12 61
        84 2 7 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2411 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 66 35
        84 2 18 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4099 ordered_query4457
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 12 35
        36 2 7 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4153 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1776_1286 :
    rowColumnCheck integerGrams directData pair1776 1286 = true := by
  apply row_decoded_column integerGrams directData pair1776 pair1286
    1286 pair_query1286.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1776 pair1286
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1776 pair1286
      35 61 22 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1776.permutations pair_query1286.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1776 pair1286
        1776 1286 112 3 3 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1776 pair_query1286
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 65 61
        38 2 26 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2367 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 65 22 61
        86 3 6 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2410 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 65 35
        86 3 9 12 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4109 ordered_query4390
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 22 35
        38 2 7 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4152 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1776_1572 :
    rowColumnCheck integerGrams directData pair1776 1572 = true := by
  apply row_decoded_column integerGrams directData pair1776 pair1572
    1572 pair_query1572.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1776 pair1572
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1776 pair1572
      35 61 29 64 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1776.permutations pair_query1572.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1776 pair1572
        1776 1572 112 3 3 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1776 pair_query1572
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 64 61
        6 2 26 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2374 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 64 29 61
        118 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2409 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 64 35
        118 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query4323
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 29 35
        6 2 7 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1776_1608 :
    rowColumnCheck integerGrams directData pair1776 1608 = true := by
  apply row_decoded_column integerGrams directData pair1776 pair1608
    1608 pair_query1608.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1776 pair1608
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1776 pair1608
      35 61 30 63 0
      0 0 0 0
      pair_query1776.permutations pair_query1608.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1776 pair1608
        1776 1608 112 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1776 pair_query1608
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 63 61
        68 1 16 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2375 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 63 30 61
        52 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2408 ordered_query2071
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 30 63 35
        52 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4117 ordered_query4256
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 30 35
        68 1 29 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1166 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1776_1745 :
    rowColumnCheck integerGrams directData pair1776 1745 = true := by
  apply row_decoded_column integerGrams directData pair1776 pair1745
    1745 pair_query1745.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1776 pair1745
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1776 pair1745
      35 61 34 62 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1776.permutations pair_query1745.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1776 pair1745
        1776 1745 112 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1776 pair_query1745
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 62 61
        64 1 26 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2379 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 62 34 61
        48 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2407 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 62 35
        48 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query4189
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 34 35
        64 1 39 36 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1596 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1776_1776 :
    rowColumnCheck integerGrams directData pair1776 1776 = true := by
  apply row_decoded_column integerGrams directData pair1776 pair1776
    1776 pair_query1776.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1776 pair1776
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1776 pair1776
      35 61 35 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1776.permutations pair_query1776.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1776 pair1776
        1776 1776 112 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1776 pair_query1776
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 61 61
        0 0 35 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 61 35 61
        112 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2406 ordered_query2406
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 35 61 35
        112 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4122 ordered_query4122
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 35 35
        0 0 61 35 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4122 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1776_1803 :
    rowColumnCheck integerGrams directData pair1776 1803 = true := by
  apply row_decoded_column integerGrams directData pair1776 pair1803
    1803 pair_query1803.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1776 pair1803
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1776 pair1803
      35 61 36 57 0
      0 0 0 0
      pair_query1776.permutations pair_query1803.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1776 pair1803
        1776 1803 112 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1776 pair_query1803
        holo_map112 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 57 61
        4 1 26 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2381 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 57 36 61
        116 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2402 ordered_query2473
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 36 57 35
        116 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4123 ordered_query3854
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 36 35
        4 1 19 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0796 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
