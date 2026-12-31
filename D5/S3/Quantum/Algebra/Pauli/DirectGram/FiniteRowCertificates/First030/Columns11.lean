/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/Columns11
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1579_0571 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/Columns11.coefficient_1579_0571
   digest: Exact coefficient_1579_0571 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1579_0571 :
    rowColumnCheck integerGrams directData pair1579 571 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0571
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair0571
      30 34 9 13 0
      0 0 0 0
      pair_query1579.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair0571
        1579 571 4 1 6 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 9 13 34
        108 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2019 ordered_query0905
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 13 9 34
        104 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2023 ordered_query0637
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 9 13 30
        104 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2287 ordered_query0901
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 13 9 30
        108 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2291 ordered_query0633
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1579_0629 :
    rowColumnCheck integerGrams directData pair1579 629 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0629
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair0629
      30 34 10 14 0
      0 0 0 0
      pair_query1579.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair0629
        1579 629 4 1 6 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 10 14 34
        236 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2020 ordered_query0972
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 10 34
        232 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2024 ordered_query0704
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 10 14 30
        232 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2288 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 14 10 30
        236 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2292 ordered_query0700
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1579_0686 :
    rowColumnCheck integerGrams directData pair1579 686 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0686
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair0686
      30 34 11 15 0
      0 0 0 0
      pair_query1579.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair0686
        1579 686 4 1 6 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 11 15 34
        228 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2021 ordered_query1039
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 15 11 34
        224 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2025 ordered_query0771
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 11 15 30
        224 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2289 ordered_query1035
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 15 11 30
        228 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2293 ordered_query0767
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1579_0956 :
    rowColumnCheck integerGrams directData pair1579 956 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0956
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair0956
      30 34 16 20 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1579.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair0956
        1579 956 4 1 6 4 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 20 34
        34 1 30 24 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2026 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 16 34
        38 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2030 ordered_query1106
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 16 20 30
        38 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2294 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 16 30
        34 1 34 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2298 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1380 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1579_1198 :
    rowColumnCheck integerGrams directData pair1579 1198 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1198
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair1198
      30 34 21 22 0
      0 0 0 0
      pair_query1579.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair1198
        1579 1198 4 1 6 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 22 34
        102 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query1508
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 21 34
        98 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query1441
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 21 22 30
        98 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2299 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 22 21 30
        102 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2300 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1579_1292 :
    rowColumnCheck integerGrams directData pair1579 1292 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1292
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair1292
      30 34 23 27 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1579.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair1292
        1579 1292 4 1 6 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 27 34
        2 1 30 24 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2033 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 23 34
        6 2 24 20 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2037 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 27 30
        6 2 25 21 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2301 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 23 30
        2 1 34 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2305 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1380 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1579_1499 :
    rowColumnCheck integerGrams directData pair1579 1499 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1499
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair1499
      30 34 28 29 0
      0 0 0 0
      pair_query1579.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair1499
        1579 1499 4 1 6 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 29 34
        70 2 24 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query1977
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 28 34
        66 2 24 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2039 ordered_query1910
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 28 29 30
        66 2 27 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2306 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 29 28 30
        70 2 26 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2307 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1579_1579 :
    rowColumnCheck integerGrams directData pair1579 1579 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1579
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair1579
      30 34 30 34 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1579.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair1579
        1579 1579 4 1 6 6 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 34 34
        0 0 30 34 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 30 34
        4 1 6 6 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 34 30
        4 1 16 16 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2308 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 30 30
        0 0 34 30 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2312 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2308 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1579_1751 :
    rowColumnCheck integerGrams directData pair1579 1751 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1751
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair1751
      30 34 35 36 0
      0 0 0 0
      pair_query1579.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair1751
        1579 1751 4 1 6 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 36 34
        68 1 6 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 35 34
        64 1 6 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 36 30
        64 1 36 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2313 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1456 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 35 30
        68 1 26 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2314 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1056 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1579_1817 :
    rowColumnCheck integerGrams directData pair1579 1817 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1817
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair1817
      30 34 37 41 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1579.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair1817
        1579 1817 4 1 6 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 37 41 34
        33 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2047 ordered_query2781
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 41 37 34
        37 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2051 ordered_query2513
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 37 41 30
        37 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2315 ordered_query2777
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 41 37 30
        33 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2319 ordered_query2509
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1579_1954 :
    rowColumnCheck integerGrams directData pair1579 1954 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1954
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair1954
      30 34 42 43 0
      0 0 0 0
      pair_query1579.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair1954
        1579 1954 4 1 6 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 42 43 34
        101 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2052 ordered_query2915
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 43 42 34
        97 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2053 ordered_query2848
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 42 43 30
        97 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2320 ordered_query2911
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 43 42 30
        101 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2321 ordered_query2844
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1579_2072 :
    rowColumnCheck integerGrams directData pair1579 2072 = true := by
  apply row_decoded_column integerGrams directData pair1579 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair2072
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1579 pair2072
      30 34 47 51 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1579.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1579 pair2072
        1579 2072 4 1 6 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1579 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 47 51 34
        49 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2057 ordered_query3451
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 51 47 34
        53 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2061 ordered_query3183
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 47 51 30
        53 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2325 ordered_query3447
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 51 47 30
        49 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2329 ordered_query3179
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
