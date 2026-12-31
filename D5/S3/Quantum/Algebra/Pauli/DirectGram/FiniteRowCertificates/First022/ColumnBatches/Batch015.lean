/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch015
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch015.coefficient_1266_2219
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1266_2219 :
    rowColumnCheck integerGrams directData pair1266 2219 = true := by
  apply row_decoded_column integerGrams directData pair1266 pair2219
    2219 pair_query2219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1266 pair2219
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1266 pair2219
      22 45 56 63 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1266.permutations pair_query2219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1266 pair2219
        1266 2219 97 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1266 pair_query2219
        holo_map097 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 56 63 45
        115 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1530 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 56 45
        18 2 7 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1537 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 63 22
        18 2 26 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 56 22
        115 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3078 ordered_query3774
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1267_0771 :
    rowColumnCheck integerGrams directData pair1267 771 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair0771
    771 pair_query0771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair0771
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair0771
      22 46 12 45 0
      0 0 0 0
      pair_query1267.permutations pair_query0771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair0771
        1267 771 99 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query0771
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 45 46
        2 1 16 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 45 12 46
        97 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1519 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 45 22
        97 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3094 ordered_query3037
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 12 22
        2 1 37 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1486 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1267_1267 :
    rowColumnCheck integerGrams directData pair1267 1267 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair1267
    1267 pair_query1267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair1267
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair1267
      22 46 22 46 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1267.permutations pair_query1267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair1267
        1267 1267 99 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query1267
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 46 46
        0 0 22 46 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 46 22 46
        99 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1520 ordered_query1520
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 22 46 22
        99 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3104 ordered_query3104
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 22 22
        0 0 46 22 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3104 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1267_1308 :
    rowColumnCheck integerGrams directData pair1267 1308 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair1308
    1308 pair_query1308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair1308
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair1308
      22 46 23 43 0
      0 0 0 0
      pair_query1267.permutations pair_query1308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair1308
        1267 1308 99 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query1308
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 43 46
        96 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 23 46
        3 2 7 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1517 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 43 22
        3 2 19 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 23 22
        96 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3125 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1267_1473 :
    rowColumnCheck integerGrams directData pair1267 1473 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair1473
    1473 pair_query1473.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair1473
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair1473
      22 46 27 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1267.permutations pair_query1473.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair1473
        1267 1473 99 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query1473
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 42 46
        100 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1501 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 42 27 46
        7 3 4 5 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1516 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 42 22
        7 3 13 9 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3109 ordered_query2836
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 27 22
        100 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3124 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1267_1511 :
    rowColumnCheck integerGrams directData pair1267 1511 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair1511
    1511 pair_query1511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair1511
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair1511
      22 46 28 41 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1267.permutations pair_query1511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair1511
        1267 1511 99 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query1511
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 41 46
        36 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 41 28 46
        71 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1515 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 41 22
        71 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3110 ordered_query2769
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 28 22
        36 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1267_1545 :
    rowColumnCheck integerGrams directData pair1267 1545 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair1545
    1545 pair_query1545.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair1545
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair1545
      22 46 29 37 0
      0 0 0 0
      pair_query1267.permutations pair_query1545.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair1545
        1267 1545 99 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query1545
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 37 46
        32 1 36 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 37 29 46
        67 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1511 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 37 22
        67 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3111 ordered_query2501
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 29 22
        32 1 17 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1267_1790 :
    rowColumnCheck integerGrams directData pair1267 1790 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair1790
    1790 pair_query1790.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair1790
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair1790
      22 46 36 44 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1267.permutations pair_query1790.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair1790
        1267 1790 99 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query1790
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 44 46
        34 1 26 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 44 36 46
        65 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1518 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 44 22
        65 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3118 ordered_query2970
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 36 22
        34 1 37 36 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1516 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1267_2185 :
    rowColumnCheck integerGrams directData pair1267 2185 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair2185
    2185 pair_query2185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair2185
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair2185
      22 46 53 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1267.permutations pair_query2185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair2185
        1267 2185 99 3 5 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query2185
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 53 65 46
        19 2 7 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1527 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 65 53 46
        112 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1539 ordered_query3597
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 53 65 22
        112 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3135 ordered_query4377
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 53 22
        19 2 23 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3573
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1267_2208 :
    rowColumnCheck integerGrams directData pair1267 2208 = true := by
  apply row_decoded_column integerGrams directData pair1267 pair2208
    2208 pair_query2208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1267 pair2208
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1267 pair2208
      22 46 55 63 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1267.permutations pair_query2208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1267 pair2208
        1267 2208 99 3 5 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1267 pair_query2208
        holo_map099 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 55 63 46
        113 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1529 ordered_query4267
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 55 46
        18 2 7 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1537 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 63 22
        18 2 27 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 63 55 22
        113 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3145 ordered_query3707
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1268_0780 :
    rowColumnCheck integerGrams directData pair1268 780 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair0780
    780 pair_query0780.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair0780
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair0780
      22 47 12 54 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1268.permutations pair_query0780.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair0780
        1268 780 83 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query0780
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 54 47
        2 1 16 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1486 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 54 12 47
        81 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1528 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 54 22
        81 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query3640
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 12 22
        2 1 8 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0326 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1268_0989 :
    rowColumnCheck integerGrams directData pair1268 989 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair0989
    989 pair_query0989.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair0989
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair0989
      22 47 16 53 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1268.permutations pair_query0989.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair0989
        1268 989 83 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query0989
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 53 47
        64 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1490 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 53 16 47
        19 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1527 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 53 22
        19 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query3573
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 16 22
        64 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1268_1182 :
    rowColumnCheck integerGrams directData pair1268 1182 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair1182
    1182 pair_query1182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair1182
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair1182
      22 47 20 52 0
      0 0 0 0
      pair_query1268.permutations pair_query1182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair1182
        1268 1182 83 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query1182
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 52 47
        68 1 34 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 52 20 47
        23 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1526 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 52 22
        23 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3169 ordered_query3506
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 20 22
        68 1 8 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1268_1227 :
    rowColumnCheck integerGrams directData pair1268 1227 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair1227
    1227 pair_query1227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair1227
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair1227
      22 47 21 51 0
      0 0 0 0
      pair_query1268.permutations pair_query1227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair1227
        1268 1227 83 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query1227
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 51 47
        4 1 34 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 51 21 47
        87 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1525 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 51 22
        87 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3170 ordered_query3439
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 21 22
        4 1 8 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1268_1268 :
    rowColumnCheck integerGrams directData pair1268 1268 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair1268
    1268 pair_query1268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair1268
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair1268
      22 47 22 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1268.permutations pair_query1268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair1268
        1268 1268 83 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query1268
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 47 47
        0 0 22 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1496 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1521 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 47 22 47
        83 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1521 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 47 22
        83 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3171 ordered_query3171
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 22 22
        0 0 47 22 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3171 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1268_1564 :
    rowColumnCheck integerGrams directData pair1268 1564 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair1564
    1564 pair_query1564.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair1564
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair1564
      22 47 29 56 0
      0 0 0 0
      pair_query1268.permutations pair_query1564.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair1564
        1268 1564 83 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query1564
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 56 47
        32 1 36 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 56 29 47
        115 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1530 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 56 22
        115 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query3774
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 29 22
        32 1 8 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0346 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1268_1801 :
    rowColumnCheck integerGrams directData pair1268 1801 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair1801
    1801 pair_query1801.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair1801
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair1801
      22 47 36 55 0
      0 0 0 0
      pair_query1268.permutations pair_query1801.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair1801
        1268 1801 83 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query1801
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 55 47
        34 1 26 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 55 36 47
        113 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1529 ordered_query2459
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 36 55 22
        113 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3185 ordered_query3707
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 36 22
        34 1 8 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0356 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1268_1999 :
    rowColumnCheck integerGrams directData pair1268 1999 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair1999
    1999 pair_query1999.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair1999
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair1999
      22 47 43 64 0
      0 0 0 0
      pair_query1268.permutations pair_query1999.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair1999
        1268 1999 83 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query1999
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 64 47
        3 2 7 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1517 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 64 43 47
        80 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1538 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 64 22
        80 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query4310
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 43 22
        3 2 20 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3213 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1268_2021 :
    rowColumnCheck integerGrams directData pair1268 2021 = true := by
  apply row_decoded_column integerGrams directData pair1268 pair2021
    2021 pair_query2021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1268 pair2021
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1268 pair2021
      22 47 44 63 0
      0 0 0 0
      pair_query1268.permutations pair_query2021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1268 pair2021
        1268 2021 83 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1268 pair_query2021
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 44 63 47
        65 2 5 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1518 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 44 47
        18 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1537 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 63 22
        18 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 44 22
        65 2 20 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query2970
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
