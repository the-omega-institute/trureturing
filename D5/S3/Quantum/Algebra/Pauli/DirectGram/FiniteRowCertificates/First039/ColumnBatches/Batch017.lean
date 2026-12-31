/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch017.coefficient_1894_1894
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Entries039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1894_1894 :
    rowColumnCheck integerGrams directData pair1894 1894 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair1894
    1894 pair_query1894.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair1894
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair1894
      39 61 39 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1894.permutations pair_query1894.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair1894
        1894 1894 157 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query1894
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 61 61
        0 0 39 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 39 61
        157 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2674 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 61 39
        157 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 39 39
        0 0 61 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4126 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1894_1945 :
    rowColumnCheck integerGrams directData pair1894 1945 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair1945
    1945 pair_query1945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair1945
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair1945
      39 61 41 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1894.permutations pair_query1945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair1945
        1894 1945 157 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query1945
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 59 61
        140 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2654 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 41 61
        17 1 22 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0904 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 59 39
        17 1 34 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 41 39
        140 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1895_0183 :
    rowColumnCheck integerGrams directData pair1895 183 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0183
    183 pair_query0183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0183
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0183
      39 62 2 52 0
      0 0 0 0
      pair_query1895.permutations pair_query0183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0183
        1895 183 221 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0183
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 52 62
        1 1 12 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 2 62
        220 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2665 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 52 39
        220 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 2 39
        1 1 35 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1402 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1895_0434 :
    rowColumnCheck integerGrams directData pair1895 434 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0434
    434 pair_query0434.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0434
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0434
      39 62 6 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1895.permutations pair_query0434.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0434
        1895 434 221 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0434
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 53 62
        5 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2619 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 6 62
        216 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 53 39
        216 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4160 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 6 39
        5 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1895_0549 :
    rowColumnCheck integerGrams directData pair1895 549 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0549
    549 pair_query0549.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0549
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0549
      39 62 8 49 0
      0 0 0 0
      pair_query1895.permutations pair_query0549.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0549
        1895 549 221 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0549
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 49 62
        205 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2621 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 8 62
        16 1 32 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 49 39
        16 1 15 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 8 39
        205 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1895_0608 :
    rowColumnCheck integerGrams directData pair1895 608 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0608
    608 pair_query0608.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0608
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0608
      39 62 9 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1895.permutations pair_query0608.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0608
        1895 608 221 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0608
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 50 62
        197 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2622 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 9 62
        24 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2663 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 50 39
        24 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 9 39
        197 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4204 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1895_0662 :
    rowColumnCheck integerGrams directData pair1895 662 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0662
    662 pair_query0662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0662
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0662
      39 62 10 47 0
      0 0 0 0
      pair_query1895.permutations pair_query0662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0662
        1895 662 221 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0662
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 47 62
        69 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 10 62
        152 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 47 39
        152 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4164 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 10 39
        69 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1895_0719 :
    rowColumnCheck integerGrams directData pair1895 719 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0719
    719 pair_query0719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0719
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0719
      39 62 11 48 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1895.permutations pair_query0719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0719
        1895 719 221 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0719
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 11 48 62
        77 3 9 14 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2624 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 11 62
        144 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 48 39
        144 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 11 39
        77 3 17 4 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4202 ordered_query0776
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1895_0884 :
    rowColumnCheck integerGrams directData pair1895 884 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0884
    884 pair_query0884.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0884
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0884
      39 62 14 51 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1895.permutations pair_query0884.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0884
        1895 884 221 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0884
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 51 62
        65 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2627 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 14 62
        156 3 16 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2664 ordered_query1000
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 14 51 39
        156 3 12 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4168 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 14 39
        65 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1895_1895 :
    rowColumnCheck integerGrams directData pair1895 1895 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair1895
    1895 pair_query1895.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair1895
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair1895
      39 62 39 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1895.permutations pair_query1895.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair1895
        1895 1895 221 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query1895
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 62 62
        0 0 39 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 62 39 62
        221 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2675 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 62 39
        221 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query4193
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 39 39
        0 0 62 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4193 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1895_1970 :
    rowColumnCheck integerGrams directData pair1895 1970 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair1970
    1970 pair_query1970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair1970
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair1970
      39 62 42 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1895.permutations pair_query1970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair1970
        1895 1970 221 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query1970
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 59 62
        204 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 42 62
        17 1 22 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 59 39
        17 1 35 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 42 39
        204 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4213 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1896_0184 :
    rowColumnCheck integerGrams directData pair1896 184 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0184
    184 pair_query0184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0184
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0184
      39 63 2 53 0
      0 0 0 0
      pair_query1896.permutations pair_query0184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0184
        1896 184 217 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0184
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 53 63
        1 1 12 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 2 63
        216 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 53 39
        216 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4223 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 2 39
        1 1 36 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1442 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1896_0433 :
    rowColumnCheck integerGrams directData pair1896 433 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0433
    433 pair_query0433.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0433
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0433
      39 63 6 52 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1896.permutations pair_query0433.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0433
        1896 433 217 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0433
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 52 63
        5 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2619 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 6 63
        220 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2665 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 52 39
        220 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4227 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 6 39
        5 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1896_0666 :
    rowColumnCheck integerGrams directData pair1896 666 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0666
    666 pair_query0666.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0666
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0666
      39 63 10 51 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1896.permutations pair_query0666.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0666
        1896 666 217 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0666
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 51 63
        69 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 10 63
        156 3 16 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2664 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 51 39
        156 3 13 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4231 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 10 39
        69 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1896_0775 :
    rowColumnCheck integerGrams directData pair1896 775 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0775
    775 pair_query0775.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0775
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0775
      39 63 12 49 0
      0 0 0 0
      pair_query1896.permutations pair_query0775.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0775
        1896 775 217 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0775
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 49 63
        201 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 12 63
        16 1 32 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 49 39
        16 1 16 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 12 39
        201 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4270 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1896_0830 :
    rowColumnCheck integerGrams directData pair1896 830 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0830
    830 pair_query0830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0830
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0830
      39 63 13 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1896.permutations pair_query0830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0830
        1896 830 217 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0830
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 50 63
        193 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2626 ordered_query3413
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 13 63
        24 2 26 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2663 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 50 39
        24 2 13 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4234 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 50 13 39
        193 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4271 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1896_0880 :
    rowColumnCheck integerGrams directData pair1896 880 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0880
    880 pair_query0880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0880
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0880
      39 63 14 47 0
      0 0 0 0
      pair_query1896.permutations pair_query0880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0880
        1896 880 217 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0880
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 47 63
        65 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 14 63
        152 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 47 39
        152 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 14 39
        65 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1896_0933 :
    rowColumnCheck integerGrams directData pair1896 933 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0933
    933 pair_query0933.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0933
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0933
      39 63 15 48 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1896.permutations pair_query0933.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0933
        1896 933 217 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0933
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 15 48 63
        73 3 9 14 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2628 ordered_query3279
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 15 63
        144 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 48 39
        144 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 48 15 39
        73 3 17 4 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4269 ordered_query1044
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1896_1896 :
    rowColumnCheck integerGrams directData pair1896 1896 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair1896
    1896 pair_query1896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair1896
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair1896
      39 63 39 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1896.permutations pair_query1896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair1896
        1896 1896 217 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query1896
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 63 63
        0 0 39 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 39 63
        217 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2676 ordered_query2676
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 39 63 39
        217 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4260 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 39 39
        0 0 63 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4260 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
