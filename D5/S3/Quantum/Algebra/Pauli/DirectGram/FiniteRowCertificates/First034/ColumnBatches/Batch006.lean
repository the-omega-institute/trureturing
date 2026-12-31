/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/ColumnBatches/Batch006.coefficient_1725_1725
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1725_1725 :
    rowColumnCheck integerGrams directData pair1725 1725 = true := by
  apply row_decoded_column integerGrams directData pair1725 pair1725
    1725 pair_query1725.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1725 pair1725
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1725 pair1725
      34 42 34 42 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1725.permutations pair_query1725.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1725 pair1725
        1725 1725 97 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1725 pair_query1725
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 42 42
        0 0 34 42 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2312 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 42 34 42
        97 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2320 ordered_query2320
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 34 42 34
        97 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2848 ordered_query2848
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 34 34
        0 0 42 34 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2848 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1725_1756 :
    rowColumnCheck integerGrams directData pair1725 1756 = true := by
  apply row_decoded_column integerGrams directData pair1725 pair1756
    1756 pair_query1756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1725 pair1756
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1725 pair1756
      34 42 35 41 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1725.permutations pair_query1756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1725 pair1756
        1725 1756 97 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1725 pair_query1756
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 41 42
        64 1 36 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2313 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 41 35 42
        33 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2319 ordered_query2387
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 35 41 34
        33 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2849 ordered_query2781
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 35 34
        64 1 27 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1106 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1725_1783 :
    rowColumnCheck integerGrams directData pair1725 1783 = true := by
  apply row_decoded_column integerGrams directData pair1725 pair1783
    1783 pair_query1783.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1725 pair1783
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1725 pair1783
      34 42 36 37 0
      0 0 0 0
      pair_query1725.permutations pair_query1783.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1725 pair1783
        1725 1783 97 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1725 pair_query1783
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 37 42
        68 1 26 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2314 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 37 36 42
        37 3 2 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2315 ordered_query2454
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 36 37 34
        37 3 9 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2850 ordered_query2513
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 36 34
        68 1 17 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0716 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1725_2186 :
    rowColumnCheck integerGrams directData pair1725 2186 = true := by
  apply row_decoded_column integerGrams directData pair1725 pair2186
    2186 pair_query2186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1725 pair2186
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1725 pair2186
      34 42 53 66 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1725.permutations pair_query2186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1725 pair2186
        1725 2186 97 3 4 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1725 pair_query2186
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 53 66 42
        117 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2331 ordered_query4464
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 66 53 42
        20 2 7 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2344 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 66 34
        20 2 26 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2867 ordered_query4456
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 66 53 34
        117 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2880 ordered_query3585
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1725_2219 :
    rowColumnCheck integerGrams directData pair1725 2219 = true := by
  apply row_decoded_column integerGrams directData pair1725 pair2219
    2219 pair_query2219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1725 pair2219
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1725 pair2219
      34 42 56 63 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1725.permutations pair_query2219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1725 pair2219
        1725 2219 97 3 4 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1725 pair_query2219
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 56 63 42
        21 2 7 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2334 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 63 56 42
        116 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2341 ordered_query3794
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 56 63 34
        116 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2870 ordered_query4255
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 56 34
        21 2 22 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2877 ordered_query3786
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0632 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1726_0546 :
    rowColumnCheck integerGrams directData pair1726 546 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair0546
    546 pair_query0546.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair0546
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair0546
      34 43 8 46 0
      0 0 0 0
      pair_query1726.permutations pair_query0546.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair0546
        1726 546 101 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query0546
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 8 46 43
        96 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2286 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 46 8 43
        5 2 7 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2324 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 46 34
        5 2 19 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2889 ordered_query3116
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 8 34
        96 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2927 ordered_query0570
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1726_1221 :
    rowColumnCheck integerGrams directData pair1726 1221 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair1221
    1221 pair_query1221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair1221
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair1221
      34 43 21 45 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1726.permutations pair_query1221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair1221
        1726 1221 101 3 3 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query1221
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 21 45 43
        98 2 27 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2299 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 45 21 43
        7 3 6 3 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2323 ordered_query1450
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 21 45 34
        7 3 10 12 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2902 ordered_query3049
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 21 34
        98 2 5 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2926 ordered_query1441
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1726_1514 :
    rowColumnCheck integerGrams directData pair1726 1514 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair1514
    1514 pair_query1514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair1514
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair1514
      34 43 28 44 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1726.permutations pair_query1514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair1514
        1726 1514 101 3 3 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query1514
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 28 44 43
        66 2 27 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2306 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 44 28 43
        39 3 6 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2322 ordered_query1919
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 28 44 34
        39 3 10 12 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2909 ordered_query2982
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 28 34
        66 2 5 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2925 ordered_query1910
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1726_1587 :
    rowColumnCheck integerGrams directData pair1726 1587 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair1587
    1587 pair_query1587.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair1587
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair1587
      34 43 30 42 0
      0 0 0 0
      pair_query1726.permutations pair_query1587.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair1587
        1726 1587 101 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query1587
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 42 43
        4 1 16 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2308 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 42 30 43
        97 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2320 ordered_query2053
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 30 42 34
        97 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2911 ordered_query2848
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 30 34
        4 1 37 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1486 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1726_1726 :
    rowColumnCheck integerGrams directData pair1726 1726 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair1726
    1726 pair_query1726.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair1726
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair1726
      34 43 34 43 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1726.permutations pair_query1726.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair1726
        1726 1726 101 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query1726
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 43 43
        0 0 34 43 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2312 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 43 34 43
        101 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2321 ordered_query2321
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 34 43 34
        101 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2915 ordered_query2915
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 34 34
        0 0 43 34 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2915 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1726_1752 :
    rowColumnCheck integerGrams directData pair1726 1752 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair1752
    1752 pair_query1752.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair1752
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair1752
      34 43 35 37 0
      0 0 0 0
      pair_query1726.permutations pair_query1752.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair1752
        1726 1752 101 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query1752
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 37 43
        64 1 36 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2313 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 37 35 43
        37 3 2 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2315 ordered_query2388
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 35 37 34
        37 3 10 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2916 ordered_query2513
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 35 34
        64 1 17 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1726_1787 :
    rowColumnCheck integerGrams directData pair1726 1787 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair1787
    1787 pair_query1787.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair1787
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair1787
      34 43 36 41 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1726.permutations pair_query1787.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair1787
        1726 1787 101 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query1787
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 41 43
        68 1 26 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2314 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 41 36 43
        33 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2319 ordered_query2455
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 36 41 34
        33 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2917 ordered_query2781
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 36 34
        68 1 37 36 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1516 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1726_2172 :
    rowColumnCheck integerGrams directData pair1726 2172 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair2172
    2172 pair_query2172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair2172
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair2172
      34 43 52 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1726.permutations pair_query2172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair2172
        1726 2172 101 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query2172
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 52 66 43
        113 3 4 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2330 ordered_query4465
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 66 52 43
        20 2 7 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2344 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 66 34
        20 2 27 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query4456
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 66 52 34
        113 3 14 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2947 ordered_query3518
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1726_2218 :
    rowColumnCheck integerGrams directData pair1726 2218 = true := by
  apply row_decoded_column integerGrams directData pair1726 pair2218
    2218 pair_query2218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1726 pair2218
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1726 pair2218
      34 43 56 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1726.permutations pair_query2218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1726 pair2218
        1726 2218 101 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1726 pair_query2218
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 56 62 43
        21 2 7 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2334 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 62 56 43
        112 3 4 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2340 ordered_query3795
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 56 62 34
        112 3 16 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2937 ordered_query4188
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 56 34
        21 2 23 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2943 ordered_query3786
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1727_0303 :
    rowColumnCheck integerGrams directData pair1727 303 = true := by
  apply row_decoded_column integerGrams directData pair1727 pair0303
    303 pair_query0303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1727 pair0303
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1727 pair0303
      34 44 4 45 0
      0 0 0 0
      pair_query1727.permutations pair_query0303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1727 pair0303
        1727 303 39 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1727 pair_query0303
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 45 44
        32 1 14 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2282 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 45 4 44
        7 3 6 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2323 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 45 34
        7 3 11 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2952 ordered_query3049
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 4 34
        32 1 37 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2993 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1484 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1727_1176 :
    rowColumnCheck integerGrams directData pair1727 1176 = true := by
  apply row_decoded_column integerGrams directData pair1727 pair1176
    1176 pair_query1176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1727 pair1176
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1727 pair1176
      34 44 20 46 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1727.permutations pair_query1176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1727 pair1176
        1727 1176 39 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1727 pair_query1176
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 46 44
        34 1 34 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2298 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 46 20 44
        5 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2324 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 46 34
        5 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2968 ordered_query3116
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 20 34
        34 1 27 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2994 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1104 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1727_1306 :
    rowColumnCheck integerGrams directData pair1727 1306 = true := by
  apply row_decoded_column integerGrams directData pair1727 pair1306
    1306 pair_query1306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1727 pair1306
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1727 pair1306
      34 44 23 41 0
      0 0 0 0
      pair_query1727.permutations pair_query1306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1727 pair1306
        1727 1306 39 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1727 pair_query1306
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 41 44
        6 2 25 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2301 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 41 23 44
        33 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2319 ordered_query1585
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 23 41 34
        33 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2971 ordered_query2781
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 23 34
        6 2 14 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2989 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1727_1468 :
    rowColumnCheck integerGrams directData pair1727 1468 = true := by
  apply row_decoded_column integerGrams directData pair1727 pair1468
    1468 pair_query1468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1727 pair1468
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1727 pair1468
      34 44 27 37 0
      0 0 0 0
      pair_query1727.permutations pair_query1468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1727 pair1468
        1727 1468 39 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1727 pair_query1468
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 37 44
        2 1 34 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2305 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 37 27 44
        37 3 2 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2315 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 37 34
        37 3 13 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2975 ordered_query2513
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 27 34
        2 1 17 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2985 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1727_1513 :
    rowColumnCheck integerGrams directData pair1727 1513 = true := by
  apply row_decoded_column integerGrams directData pair1727 pair1513
    1513 pair_query1513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1727 pair1513
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1727 pair1513
      34 44 28 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1727.permutations pair_query1513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1727 pair1513
        1727 1513 39 3 6 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1727 pair_query1513
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 28 43 44
        66 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2306 ordered_query2925
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 43 28 44
        101 3 3 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2321 ordered_query1920
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 28 43 34
        101 3 13 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2976 ordered_query2915
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 43 28 34
        66 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2991 ordered_query1910
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
