/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch001.coefficient_1921_1921
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1921_1921 :
    rowColumnCheck integerGrams directData pair1921 1921 = true := by
  apply row_decoded_column integerGrams directData pair1921 pair1921
    1921 pair_query1921.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1921 pair1921
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1921 pair1921
      40 61 40 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1921.permutations pair_query1921.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1921 pair1921
        1921 1921 149 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1921 pair_query1921
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 61 61
        0 0 40 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 61 40 61
        149 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2741 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 61 40
        149 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4127 ordered_query4127
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 40 40
        0 0 61 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4127 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1921_1946 :
    rowColumnCheck integerGrams directData pair1921 1946 = true := by
  apply row_decoded_column integerGrams directData pair1921 pair1946
    1946 pair_query1946.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1921 pair1946
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1921 pair1946
      40 61 41 60 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1921.permutations pair_query1946.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1921 pair1946
        1921 1946 149 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1921 pair_query1946
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 41 60 61
        132 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2721 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 41 61
        17 1 23 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0944 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 60 40
        17 1 34 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 41 40
        132 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4147 ordered_query2787
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1922_0247 :
    rowColumnCheck integerGrams directData pair1922 247 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair0247
    247 pair_query0247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair0247
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair0247
      40 62 3 52 0
      0 0 0 0
      pair_query1922.permutations pair_query0247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair0247
        1922 247 213 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query0247
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 52 62
        1 1 13 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 52 3 62
        212 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2732 ordered_query0263
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 3 52 40
        212 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4157 ordered_query3524
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 3 40
        1 1 35 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1403 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1922_0494 :
    rowColumnCheck integerGrams directData pair1922 494 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair0494
    494 pair_query0494.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair0494
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair0494
      40 62 7 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1922.permutations pair_query0494.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair0494
        1922 494 213 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query0494
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 7 53 62
        5 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2687 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 53 7 62
        208 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2733 ordered_query0531
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 7 53 40
        208 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4161 ordered_query3591
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 7 40
        5 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query0509
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1922_0550 :
    rowColumnCheck integerGrams directData pair1922 550 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair0550
    550 pair_query0550.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair0550
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair0550
      40 62 8 50 0
      0 0 0 0
      pair_query1922.permutations pair_query0550.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair0550
        1922 550 213 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query0550
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 8 50 62
        197 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2688 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 8 62
        16 1 33 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 50 40
        16 1 15 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 8 40
        197 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query0576
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1922_0607 :
    rowColumnCheck integerGrams directData pair1922 607 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair0607
    607 pair_query0607.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair0607
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair0607
      40 62 9 49 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1922.permutations pair_query0607.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair0607
        1922 607 213 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query0607
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 9 49 62
        205 3 10 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2689 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 9 62
        24 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 49 40
        24 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4163 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 9 40
        205 3 17 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query0643
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1922_0663 :
    rowColumnCheck integerGrams directData pair1922 663 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair0663
    663 pair_query0663.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair0663
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair0663
      40 62 10 48 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1922.permutations pair_query0663.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair0663
        1922 663 213 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query0663
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 10 48 62
        77 3 10 14 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2690 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 10 62
        152 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 48 40
        152 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4164 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 10 40
        77 3 17 3 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4202 ordered_query0710
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1922_0718 :
    rowColumnCheck integerGrams directData pair1922 718 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair0718
    718 pair_query0718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair0718
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair0718
      40 62 11 47 0
      0 0 0 0
      pair_query1922.permutations pair_query0718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair0718
        1922 718 213 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query0718
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 47 62
        69 2 13 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2691 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 11 62
        144 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 47 40
        144 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 11 40
        69 2 25 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1922_0936 :
    rowColumnCheck integerGrams directData pair1922 936 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair0936
    936 pair_query0936.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair0936
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair0936
      40 62 15 51 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1922.permutations pair_query0936.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair0936
        1922 936 213 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query0936
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 15 51 62
        65 2 13 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2695 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 15 62
        148 3 16 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2731 ordered_query1067
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 15 51 40
        148 3 12 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4169 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 15 40
        65 2 26 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query1045
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1922_1922 :
    rowColumnCheck integerGrams directData pair1922 1922 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair1922
    1922 pair_query1922.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair1922
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair1922
      40 62 40 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1922.permutations pair_query1922.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair1922
        1922 1922 213 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query1922
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 62 62
        0 0 40 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 62 40 62
        213 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2742 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 62 40
        213 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4194 ordered_query4194
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 40 40
        0 0 62 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4194 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1922_1971 :
    rowColumnCheck integerGrams directData pair1922 1971 = true := by
  apply row_decoded_column integerGrams directData pair1922 pair1971
    1971 pair_query1971.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1922 pair1971
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1922 pair1971
      40 62 42 60 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1922.permutations pair_query1971.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1922 pair1971
        1922 1971 213 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1922 pair_query1971
        holo_map213 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 60 62
        196 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2722 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 42 62
        17 1 23 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 60 40
        17 1 35 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 42 40
        196 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4214 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1923_0248 :
    rowColumnCheck integerGrams directData pair1923 248 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair0248
    248 pair_query0248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair0248
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair0248
      40 63 3 53 0
      0 0 0 0
      pair_query1923.permutations pair_query0248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair0248
        1923 248 209 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query0248
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 53 63
        1 1 13 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 53 3 63
        208 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2733 ordered_query0264
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 3 53 40
        208 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4224 ordered_query3591
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 3 40
        1 1 36 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1443 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1923_0493 :
    rowColumnCheck integerGrams directData pair1923 493 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair0493
    493 pair_query0493.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair0493
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair0493
      40 63 7 52 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1923.permutations pair_query0493.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair0493
        1923 493 209 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query0493
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 7 52 63
        5 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2687 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 52 7 63
        212 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2732 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 52 40
        212 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4228 ordered_query3524
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 7 40
        5 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query0509
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1923_0722 :
    rowColumnCheck integerGrams directData pair1923 722 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair0722
    722 pair_query0722.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair0722
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair0722
      40 63 11 51 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1923.permutations pair_query0722.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair0722
        1923 722 209 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query0722
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 51 63
        69 2 13 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2691 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 11 63
        148 3 16 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2731 ordered_query0800
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 11 51 40
        148 3 13 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4232 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 11 40
        69 2 27 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1923_0776 :
    rowColumnCheck integerGrams directData pair1923 776 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair0776
    776 pair_query0776.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair0776
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair0776
      40 63 12 50 0
      0 0 0 0
      pair_query1923.permutations pair_query0776.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair0776
        1923 776 209 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query0776
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 12 50 63
        193 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2692 ordered_query3413
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 12 63
        16 1 33 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 50 40
        16 1 16 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 50 12 40
        193 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4271 ordered_query0844
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1923_0829 :
    rowColumnCheck integerGrams directData pair1923 829 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair0829
    829 pair_query0829.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair0829
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair0829
      40 63 13 49 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1923.permutations pair_query0829.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair0829
        1923 829 209 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query0829
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 13 49 63
        201 3 10 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2693 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 13 63
        24 2 27 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 49 40
        24 2 13 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 13 40
        201 3 17 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4270 ordered_query0911
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1923_0881 :
    rowColumnCheck integerGrams directData pair1923 881 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair0881
    881 pair_query0881.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair0881
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair0881
      40 63 14 48 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1923.permutations pair_query0881.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair0881
        1923 881 209 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query0881
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 14 48 63
        73 3 10 14 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2694 ordered_query3279
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 14 63
        152 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 48 40
        152 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4235 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 48 14 40
        73 3 17 3 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4269 ordered_query0978
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1923_0932 :
    rowColumnCheck integerGrams directData pair1923 932 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair0932
    932 pair_query0932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair0932
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair0932
      40 63 15 47 0
      0 0 0 0
      pair_query1923.permutations pair_query0932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair0932
        1923 932 209 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query0932
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 15 47 63
        65 2 13 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2695 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 15 63
        144 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 47 40
        144 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 15 40
        65 2 25 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query1045
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1923_1923 :
    rowColumnCheck integerGrams directData pair1923 1923 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair1923
    1923 pair_query1923.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair1923
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair1923
      40 63 40 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1923.permutations pair_query1923.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair1923
        1923 1923 209 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query1923
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 63 63
        0 0 40 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 63 40 63
        209 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2743 ordered_query2743
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 40 63 40
        209 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4261 ordered_query4261
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 40 40
        0 0 63 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4261 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1923_1995 :
    rowColumnCheck integerGrams directData pair1923 1995 = true := by
  apply row_decoded_column integerGrams directData pair1923 pair1995
    1995 pair_query1995.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1923 pair1995
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1923 pair1995
      40 63 43 60 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1923.permutations pair_query1995.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1923 pair1995
        1923 1995 209 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1923 pair_query1995
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 43 60 63
        192 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2723 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 43 63
        17 1 23 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 60 40
        17 1 36 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 43 40
        192 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query2921
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1924_0249 :
    rowColumnCheck integerGrams directData pair1924 249 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair0249
    249 pair_query0249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair0249
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair0249
      40 64 3 54 0
      0 0 0 0
      pair_query1924.permutations pair_query0249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair0249
        1924 249 147 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query0249
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 54 64
        1 1 13 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 3 64
        146 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2734 ordered_query0265
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 3 54 40
        146 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4291 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 3 40
        1 1 37 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1483 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1924_0986 :
    rowColumnCheck integerGrams directData pair1924 986 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair0986
    986 pair_query0986.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair0986
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair0986
      40 64 16 50 0
      0 0 0 0
      pair_query1924.permutations pair_query0986.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair0986
        1924 986 147 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query0986
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 16 50 64
        131 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2696 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 16 64
        16 1 33 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 50 40
        16 1 17 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 16 40
        131 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4338 ordered_query1112
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1924_1035 :
    rowColumnCheck integerGrams directData pair1924 1035 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair1035
    1035 pair_query1035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair1035
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair1035
      40 64 17 49 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1924.permutations pair_query1035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair1035
        1924 1035 147 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query1035
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 17 49 64
        139 3 10 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2697 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 17 64
        24 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 49 40
        24 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4305 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 17 40
        139 3 17 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4337 ordered_query1179
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1924_1083 :
    rowColumnCheck integerGrams directData pair1924 1083 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair1083
    1083 pair_query1083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair1083
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair1083
      40 64 18 48 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1924.permutations pair_query1083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair1083
        1924 1083 147 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query1083
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 18 48 64
        11 3 10 14 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2698 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 18 64
        152 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 48 40
        152 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4306 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 18 40
        11 3 17 3 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4336 ordered_query1246
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1924_1130 :
    rowColumnCheck integerGrams directData pair1924 1130 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair1130
    1130 pair_query1130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair1130
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair1130
      40 64 19 47 0
      0 0 0 0
      pair_query1924.permutations pair_query1130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair1130
        1924 1130 147 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query1130
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 19 47 64
        3 2 13 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2699 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 19 64
        144 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 47 40
        144 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4307 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 19 40
        3 2 25 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query1313
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1924_1447 :
    rowColumnCheck integerGrams directData pair1924 1447 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair1447
    1447 pair_query1447.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair1447
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair1447
      40 64 26 56 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1924.permutations pair_query1447.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair1447
        1924 1447 147 3 7 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query1447
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 26 56 64
        35 2 13 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2706 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 56 26 64
        176 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2736 ordered_query1806
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 26 56 40
        176 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4314 ordered_query3792
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 26 40
        35 2 26 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4344 ordered_query1782
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1924_1705 :
    rowColumnCheck integerGrams directData pair1924 1705 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair1705
    1705 pair_query1705.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair1705
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair1705
      40 64 33 55 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1924.permutations pair_query1705.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair1705
        1924 1705 147 3 7 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query1705
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 33 55 64
        33 2 13 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2713 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 55 33 64
        178 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2735 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 55 40
        178 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4321 ordered_query3725
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 33 40
        33 2 27 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4343 ordered_query2251
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1924_1924 :
    rowColumnCheck integerGrams directData pair1924 1924 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair1924
    1924 pair_query1924.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair1924
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair1924
      40 64 40 64 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1924.permutations pair_query1924.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair1924
        1924 1924 147 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query1924
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 64 64
        0 0 40 64 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 64 40 64
        147 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2744 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 64 40
        147 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query4328
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 40 40
        0 0 64 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4328 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1924_2018 :
    rowColumnCheck integerGrams directData pair1924 2018 = true := by
  apply row_decoded_column integerGrams directData pair1924 pair2018
    2018 pair_query2018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1924 pair2018
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1924 pair2018
      40 64 44 60 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1924.permutations pair_query2018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1924 pair2018
        1924 2018 147 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1924 pair_query2018
        holo_map147 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 44 60 64
        130 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2724 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 44 64
        17 1 23 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0947 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 60 40
        17 1 37 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1513 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 44 40
        130 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4348 ordered_query2988
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1925_0250 :
    rowColumnCheck integerGrams directData pair1925 250 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair0250
    250 pair_query0250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair0250
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair0250
      40 65 3 55 0
      0 0 0 0
      pair_query1925.permutations pair_query0250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair0250
        1925 250 179 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query0250
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 55 65
        1 1 13 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 55 3 65
        178 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2735 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 55 40
        178 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query3725
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 3 40
        1 1 38 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1523 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1925_1139 :
    rowColumnCheck integerGrams directData pair1925 1139 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair1139
    1139 pair_query1139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1139
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair1139
      40 65 19 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1925.permutations pair_query1139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair1139
        1925 1139 179 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query1139
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 19 56 65
        3 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2699 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 56 19 65
        176 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2736 ordered_query1338
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 19 56 40
        176 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4374 ordered_query3792
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 19 40
        3 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query1313
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1925_1315 :
    rowColumnCheck integerGrams directData pair1925 1315 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair1315
    1315 pair_query1315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1315
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair1315
      40 65 23 50 0
      0 0 0 0
      pair_query1925.permutations pair_query1315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair1315
        1925 1315 179 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query1315
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 23 50 65
        163 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2703 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 23 65
        16 1 33 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 50 40
        16 1 18 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 23 40
        163 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query1581
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1925_1357 :
    rowColumnCheck integerGrams directData pair1925 1357 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair1357
    1357 pair_query1357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1357
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair1357
      40 65 24 49 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1925.permutations pair_query1357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair1357
        1925 1357 179 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query1357
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 24 49 65
        171 3 10 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2704 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 24 65
        24 2 27 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 49 40
        24 2 15 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 24 40
        171 3 17 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query1648
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1925_1398 :
    rowColumnCheck integerGrams directData pair1925 1398 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair1398
    1398 pair_query1398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1398
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair1398
      40 65 25 48 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1925.permutations pair_query1398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair1398
        1925 1398 179 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query1398
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 25 48 65
        43 3 10 14 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2705 ordered_query3281
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 25 65
        152 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 48 40
        152 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4380 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 48 25 40
        43 3 17 3 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4403 ordered_query1715
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1925_1438 :
    rowColumnCheck integerGrams directData pair1925 1438 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair1438
    1438 pair_query1438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1438
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair1438
      40 65 26 47 0
      0 0 0 0
      pair_query1925.permutations pair_query1438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair1438
        1925 1438 179 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query1438
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 26 47 65
        35 2 13 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2706 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 26 65
        144 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 47 40
        144 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 26 40
        35 2 25 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query1782
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1925_1704 :
    rowColumnCheck integerGrams directData pair1925 1704 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair1704
    1704 pair_query1704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1704
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair1704
      40 65 33 54 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1925.permutations pair_query1704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair1704
        1925 1704 179 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query1704
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 33 54 65
        33 2 13 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2713 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 33 65
        146 3 16 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2734 ordered_query2276
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 33 54 40
        146 3 12 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4388 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 33 40
        33 2 26 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4409 ordered_query2251
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1925_1925 :
    rowColumnCheck integerGrams directData pair1925 1925 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair1925
    1925 pair_query1925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair1925
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair1925
      40 65 40 65 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1925.permutations pair_query1925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair1925
        1925 1925 179 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query1925
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 65 65
        0 0 40 65 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2745 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 65 40 65
        179 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2745 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 65 40
        179 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query4395
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 40 40
        0 0 65 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4395 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1925_2040 :
    rowColumnCheck integerGrams directData pair1925 2040 = true := by
  apply row_decoded_column integerGrams directData pair1925 pair2040
    2040 pair_query2040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1925 pair2040
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1925 pair2040
      40 65 45 60 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1925.permutations pair_query2040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1925 pair2040
        1925 2040 179 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1925 pair_query2040
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 45 60 65
        162 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2725 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 45 65
        17 1 23 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0948 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 60 40
        17 1 38 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 45 40
        162 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4415 ordered_query3055
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1926_0251 :
    rowColumnCheck integerGrams directData pair1926 251 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair0251
    251 pair_query0251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair0251
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair0251
      40 66 3 56 0
      0 0 0 0
      pair_query1926.permutations pair_query0251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair0251
        1926 251 177 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query0251
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 56 66
        1 1 13 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 56 3 66
        176 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2736 ordered_query0267
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 3 56 40
        176 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4425 ordered_query3792
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 3 40
        1 1 39 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1926_1138 :
    rowColumnCheck integerGrams directData pair1926 1138 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair1138
    1138 pair_query1138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1138
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair1138
      40 66 19 55 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1926.permutations pair_query1138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair1138
        1926 1138 177 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1138
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 19 55 66
        3 2 13 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2699 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 55 19 66
        178 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2735 ordered_query1339
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 19 55 40
        178 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4441 ordered_query3725
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 19 40
        3 2 27 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4477 ordered_query1313
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1926_1445 :
    rowColumnCheck integerGrams directData pair1926 1445 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair1445
    1445 pair_query1445.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1445
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair1445
      40 66 26 54 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1926.permutations pair_query1445.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair1445
        1926 1445 177 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1445
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 26 54 66
        35 2 13 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2706 ordered_query3684
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 54 26 66
        146 3 16 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2734 ordered_query1808
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 26 54 40
        146 3 13 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4448 ordered_query3658
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 54 26 40
        35 2 27 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4476 ordered_query1782
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0760 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1926_1595 :
    rowColumnCheck integerGrams directData pair1926 1595 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair1595
    1595 pair_query1595.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1595
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair1595
      40 66 30 50 0
      0 0 0 0
      pair_query1926.permutations pair_query1595.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair1595
        1926 1595 177 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1595
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 30 50 66
        161 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2710 ordered_query3416
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 30 66
        16 1 33 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 50 40
        16 1 19 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 50 30 40
        161 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4472 ordered_query2050
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1926_1630 :
    rowColumnCheck integerGrams directData pair1926 1630 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair1630
    1630 pair_query1630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1630
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair1630
      40 66 31 49 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1926.permutations pair_query1630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair1630
        1926 1630 177 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1630
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 31 49 66
        169 3 10 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2711 ordered_query3349
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 31 66
        24 2 27 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 49 40
        24 2 16 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4453 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 49 31 40
        169 3 17 3 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4471 ordered_query2117
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1926_1664 :
    rowColumnCheck integerGrams directData pair1926 1664 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair1664
    1664 pair_query1664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1664
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair1664
      40 66 32 48 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1926.permutations pair_query1664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair1664
        1926 1664 177 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1664
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 32 48 66
        41 3 10 14 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2712 ordered_query3282
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 32 66
        152 2 27 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 48 40
        152 2 16 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4454 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 48 32 40
        41 3 17 3 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4470 ordered_query2184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1926_1697 :
    rowColumnCheck integerGrams directData pair1926 1697 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair1697
    1697 pair_query1697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1697
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair1697
      40 66 33 47 0
      0 0 0 0
      pair_query1926.permutations pair_query1697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair1697
        1926 1697 177 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1697
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 33 47 66
        33 2 13 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2713 ordered_query3215
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 33 66
        144 2 25 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 47 40
        144 2 16 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 47 33 40
        33 2 25 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4469 ordered_query2251
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1926_1926 :
    rowColumnCheck integerGrams directData pair1926 1926 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair1926
    1926 pair_query1926.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair1926
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair1926
      40 66 40 66 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1926.permutations pair_query1926.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair1926
        1926 1926 177 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query1926
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 66 66
        0 0 40 66 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 66 40 66
        177 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2746 ordered_query2746
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 40 66 40
        177 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4462 ordered_query4462
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 40 40
        0 0 66 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4462 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1926_2061 :
    rowColumnCheck integerGrams directData pair1926 2061 = true := by
  apply row_decoded_column integerGrams directData pair1926 pair2061
    2061 pair_query2061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1926 pair2061
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1926 pair2061
      40 66 46 60 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1926.permutations pair_query2061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1926 pair2061
        1926 2061 177 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1926 pair_query2061
        holo_map177 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 46 60 66
        160 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2726 ordered_query4086
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 46 66
        17 1 23 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0949 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 60 40
        17 1 39 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 60 46 40
        160 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4482 ordered_query3122
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
