/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch012.coefficient_1559_1317
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1559_1317 :
    rowColumnCheck integerGrams directData pair1559 1317 = true := by
  apply row_decoded_column integerGrams directData pair1559 pair1317
    1317 pair_query1317.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1559 pair1317
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1559 pair1317
      29 51 23 52 0
      0 0 0 0
      pair_query1559.permutations pair_query1317.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1559 pair1317
        1559 1317 119 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1559 pair_query1317
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 52 51
        64 1 15 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 52 23 51
        55 3 4 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1995 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 52 29
        55 3 8 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query3513
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 23 29
        64 1 38 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3469 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1525 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1559_1484 :
    rowColumnCheck integerGrams directData pair1559 1484 = true := by
  apply row_decoded_column integerGrams directData pair1559 pair1484
    1484 pair_query1484.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1559 pair1484
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1559 pair1484
      29 51 27 53 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1559.permutations pair_query1484.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1559 pair1484
        1559 1484 119 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1559 pair_query1484
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 53 51
        68 1 35 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 53 27 51
        51 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1996 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 53 29
        51 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query3580
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 27 29
        68 1 28 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1145 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1559_1517 :
    rowColumnCheck integerGrams directData pair1559 1517 = true := by
  apply row_decoded_column integerGrams directData pair1559 pair1517
    1517 pair_query1517.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1559 pair1517
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1559 pair1517
      29 51 28 47 0
      0 0 0 0
      pair_query1559.permutations pair_query1517.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1559 pair1517
        1559 1517 119 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1559 pair_query1517
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 47 51
        4 1 35 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 47 28 51
        115 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1990 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 47 29
        115 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3445 ordered_query3178
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 28 29
        4 1 18 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3464 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0745 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1559_1559 :
    rowColumnCheck integerGrams directData pair1559 1559 = true := by
  apply row_decoded_column integerGrams directData pair1559 pair1559
    1559 pair_query1559.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1559 pair1559
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1559 pair1559
      29 51 29 51 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1559.permutations pair_query1559.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1559 pair1559
        1559 1559 119 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1559 pair_query1559
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 51 51
        0 0 29 51 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1994 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 51 29 51
        119 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1994 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 51 29
        119 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3446 ordered_query3446
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 29 29
        0 0 51 29 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3446 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1559_1769 :
    rowColumnCheck integerGrams directData pair1559 1769 = true := by
  apply row_decoded_column integerGrams directData pair1559 pair1769
    1769 pair_query1769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1559 pair1769
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1559 pair1769
      29 51 35 54 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1559.permutations pair_query1769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1559 pair1769
        1559 1769 119 3 4 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1559 pair_query1769
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 54 51
        6 2 23 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 54 35 51
        113 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1997 ordered_query2396
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 35 54 29
        113 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3452 ordered_query3647
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 35 29
        6 2 6 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3471 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1559_1976 :
    rowColumnCheck integerGrams directData pair1559 1976 = true := by
  apply row_decoded_column integerGrams directData pair1559 pair1976
    1976 pair_query1976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1559 pair1976
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1559 pair1976
      29 51 42 65 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1559.permutations pair_query1976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1559 pair1976
        1559 1976 119 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1559 pair_query1976
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 42 65 51
        39 3 4 17 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1985 ordered_query4406
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 65 42 51
        80 2 6 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2008 ordered_query2865
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 42 65 29
        80 2 23 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3459 ordered_query4384
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 65 42 29
        39 3 14 9 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3482 ordered_query2843
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1559_2042 :
    rowColumnCheck integerGrams directData pair1559 2042 = true := by
  apply row_decoded_column integerGrams directData pair1559 pair2042
    2042 pair_query2042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1559 pair2042
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1559 pair2042
      29 51 45 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1559.permutations pair_query2042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1559 pair2042
        1559 2042 119 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1559 pair_query2042
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 45 62 51
        65 2 6 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1988 ordered_query4205
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 62 45 51
        54 3 4 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2005 ordered_query3066
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 45 62 29
        54 3 14 9 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3462 ordered_query4183
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 62 45 29
        65 2 23 15 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3479 ordered_query3044
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1560_0313 :
    rowColumnCheck integerGrams directData pair1560 313 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair0313
    313 pair_query0313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair0313
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair0313
      29 52 4 55 0
      0 0 0 0
      pair_query1560.permutations pair_query0313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair0313
        1560 313 55 3 4 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query0313
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 55 52
        102 2 19 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1947 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 55 4 52
        81 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1998 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 55 29
        81 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3488 ordered_query3714
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 4 29
        102 2 6 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3539 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1560_1186 :
    rowColumnCheck integerGrams directData pair1560 1186 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair1186
    1186 pair_query1186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair1186
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair1186
      29 52 20 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1560.permutations pair_query1186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair1186
        1560 1186 55 3 4 5 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query1186
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 56 52
        100 2 23 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1963 ordered_query3804
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 56 20 52
        83 3 5 4 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1999 ordered_query1392
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 20 56 29
        83 3 9 13 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3504 ordered_query3781
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 56 20 29
        100 2 6 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3540 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1560_1316 :
    rowColumnCheck integerGrams directData pair1560 1316 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair1316
    1316 pair_query1316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair1316
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair1316
      29 52 23 51 0
      0 0 0 0
      pair_query1560.permutations pair_query1316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair1316
        1560 1316 55 3 4 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query1316
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 51 52
        64 1 15 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 51 23 52
        119 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1994 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 51 29
        119 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3507 ordered_query3446
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 23 29
        64 1 28 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1125 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1560_1478 :
    rowColumnCheck integerGrams directData pair1560 1478 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair1478
    1478 pair_query1478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair1478
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair1478
      29 52 27 47 0
      0 0 0 0
      pair_query1560.permutations pair_query1478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair1478
        1560 1478 55 3 4 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query1478
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 47 52
        68 1 35 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 47 27 52
        115 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1990 ordered_query1861
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 27 47 29
        115 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3511 ordered_query3178
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 27 29
        68 1 18 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0745 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1560_1523 :
    rowColumnCheck integerGrams directData pair1560 1523 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair1523
    1523 pair_query1523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair1523
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair1523
      29 52 28 53 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1560.permutations pair_query1523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair1523
        1560 1523 55 3 4 3 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query1523
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 53 52
        4 1 35 38 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 53 28 52
        51 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1996 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 53 29
        51 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3512 ordered_query3580
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 28 29
        4 1 28 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1145 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1560_1560 :
    rowColumnCheck integerGrams directData pair1560 1560 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair1560
    1560 pair_query1560.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair1560
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair1560
      29 52 29 52 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1560.permutations pair_query1560.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair1560
        1560 1560 55 3 4 4 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query1560
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 52 52
        0 0 29 52 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1995 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 52 29 52
        55 3 4 4 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1995 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 52 29
        55 3 9 9 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query3513
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 29 29
        0 0 52 29 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3513 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1560_1737 :
    rowColumnCheck integerGrams directData pair1560 1737 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair1737
    1737 pair_query1737.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair1737
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair1737
      29 52 34 54 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1560.permutations pair_query1737.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair1737
        1560 1737 55 3 4 6 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query1737
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 54 52
        70 2 23 15 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1977 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 54 34 52
        113 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1997 ordered_query2330
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 34 54 29
        113 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3518 ordered_query3647
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 34 29
        70 2 6 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3538 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1560_1951 :
    rowColumnCheck integerGrams directData pair1560 1951 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair1951
    1951 pair_query1951.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair1951
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair1951
      29 52 41 65 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1560.permutations pair_query1951.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair1951
        1560 1951 55 3 4 7 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query1951
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 41 65 52
        103 3 4 17 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1984 ordered_query4407
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 65 41 52
        80 2 6 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2008 ordered_query2799
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 41 65 29
        80 2 22 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3525 ordered_query4384
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 65 41 29
        103 3 14 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3549 ordered_query2776
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1560_2041 :
    rowColumnCheck integerGrams directData pair1560 2041 = true := by
  apply row_decoded_column integerGrams directData pair1560 pair2041
    2041 pair_query2041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1560 pair2041
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1560 pair2041
      29 52 45 61 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1560.permutations pair_query2041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1560 pair2041
        1560 2041 55 3 4 8 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1560 pair_query2041
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 45 61 52
        65 2 6 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1988 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 61 45 52
        118 3 4 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2004 ordered_query3067
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 45 61 29
        118 3 14 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3529 ordered_query4116
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 45 29
        65 2 22 15 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3545 ordered_query3044
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0631 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1561_0055 :
    rowColumnCheck integerGrams directData pair1561 55 = true := by
  apply row_decoded_column integerGrams directData pair1561 pair0055
    55 pair_query0055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1561 pair0055
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1561 pair0055
      29 53 0 55 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1561.permutations pair_query0055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1561 pair0055
        1561 55 51 2 7 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1561 pair_query0055
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 55 53
        98 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1943 ordered_query3738
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 55 0 53
        81 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1998 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 55 29
        81 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3551 ordered_query3714
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 55 0 29
        98 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3606 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1561_0992 :
    rowColumnCheck integerGrams directData pair1561 992 = true := by
  apply row_decoded_column integerGrams directData pair1561 pair0992
    992 pair_query0992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1561 pair0992
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1561 pair0992
      29 53 16 56 0
      0 0 0 0
      pair_query1561.permutations pair_query0992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1561 pair0992
        1561 992 51 2 7 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1561 pair_query0992
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 56 53
        96 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query3805
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 56 16 53
        83 3 5 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1999 ordered_query1125
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 16 56 29
        83 3 8 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3567 ordered_query3781
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 56 16 29
        96 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3607 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1561_1312 :
    rowColumnCheck integerGrams directData pair1561 1312 = true := by
  apply row_decoded_column integerGrams directData pair1561 pair1312
    1312 pair_query1312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1561 pair1312
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1561 pair1312
      29 53 23 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1561.permutations pair_query1312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1561 pair1312
        1561 1312 51 2 7 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1561 pair_query1312
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 47 53
        64 1 15 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 47 23 53
        115 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1990 ordered_query1594
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 23 47 29
        115 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3574 ordered_query3178
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 23 29
        64 1 18 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0725 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
