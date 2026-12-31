/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch013
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch013.coefficient_2067_0309
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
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

theorem coefficient_2067_0309 :
    rowColumnCheck integerGrams directData pair2067 309 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0309
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair0309
      46 66 4 51 0
      0 0 0 0
      pair_query2067.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair0309
        2067 309 17 1 19 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 51 66
        37 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3086 ordered_query3483
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 51 4 66
        52 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3133 ordered_query0334
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 4 51 46
        52 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4426 ordered_query3463
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 51 4 46
        37 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4473 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2067_0552 :
    rowColumnCheck integerGrams directData pair2067 552 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0552
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair0552
      46 66 8 52 0
      0 0 0 0
      pair_query2067.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair0552
        2067 552 17 1 19 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 8 52 66
        101 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3090 ordered_query3550
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 52 8 66
        116 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3134 ordered_query0602
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 8 52 46
        116 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4430 ordered_query3530
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 52 8 46
        101 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4474 ordered_query0582
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2067_0779 :
    rowColumnCheck integerGrams directData pair2067 779 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0779
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair0779
      46 66 12 53 0
      0 0 0 0
      pair_query2067.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair0779
        2067 779 17 1 19 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 53 66
        97 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3094 ordered_query3617
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 53 12 66
        112 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3135 ordered_query0870
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 12 53 46
        112 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4434 ordered_query3597
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 53 12 46
        97 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4475 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2067_0990 :
    rowColumnCheck integerGrams directData pair2067 990 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair0990
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair0990
      46 66 16 54 0
      0 0 0 0
      pair_query2067.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair0990
        2067 990 17 1 19 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 54 66
        35 2 19 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query3684
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 16 66
        50 2 27 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3136 ordered_query1138
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 16 54 46
        50 2 19 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4438 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 54 16 46
        35 2 27 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4476 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2067_1320 :
    rowColumnCheck integerGrams directData pair2067 1320 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1320
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1320
      46 66 23 55 0
      0 0 0 0
      pair_query2067.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1320
        2067 1320 17 1 19 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 55 66
        3 2 19 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 23 66
        18 2 27 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 55 46
        18 2 19 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 23 46
        3 2 27 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4477 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2067_1601 :
    rowColumnCheck integerGrams directData pair2067 1601 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1601
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1601
      46 66 30 56 0
      0 0 0 0
      pair_query2067.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1601
        2067 1601 17 1 19 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 56 66
        1 1 19 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3112 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0789 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 30 66
        16 1 39 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 56 46
        16 1 19 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0789 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 30 46
        1 1 39 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1569 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2067_1833 :
    rowColumnCheck integerGrams directData pair2067 1833 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1833
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1833
      46 66 37 57 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2067.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1833
        2067 1833 17 1 19 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 57 66
        32 1 17 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3119 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 57 37 66
        49 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3139 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 57 46
        49 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4459 ordered_query3865
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 37 46
        32 1 19 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4479 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0767 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2067_1863 :
    rowColumnCheck integerGrams directData pair2067 1863 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1863
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1863
      46 66 38 58 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2067.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1863
        2067 1863 17 1 19 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 38 58 66
        40 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3120 ordered_query3952
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 58 38 66
        57 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3140 ordered_query2612
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 38 58 46
        57 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4460 ordered_query3932
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 58 38 46
        40 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4480 ordered_query2592
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2067_1892 :
    rowColumnCheck integerGrams directData pair2067 1892 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1892
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1892
      46 66 39 59 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2067.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1892
        2067 1892 17 1 19 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 39 59 66
        168 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3121 ordered_query4019
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 59 39 66
        185 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3141 ordered_query2679
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 39 59 46
        185 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4461 ordered_query3999
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 59 39 46
        168 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4481 ordered_query2659
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2067_1920 :
    rowColumnCheck integerGrams directData pair2067 1920 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1920
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1920
      46 66 40 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2067.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1920
        2067 1920 17 1 19 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 40 60 66
        160 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3122 ordered_query4086
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 60 40 66
        177 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3142 ordered_query2746
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 40 60 46
        177 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4462 ordered_query4066
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 60 40 46
        160 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4482 ordered_query2726
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2067_1947 :
    rowColumnCheck integerGrams directData pair2067 1947 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1947
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1947
      46 66 41 61 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2067.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1947
        2067 1947 17 1 19 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 61 66
        36 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3123 ordered_query4153
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 61 41 66
        53 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3143 ordered_query2813
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 41 61 46
        53 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4463 ordered_query4133
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 61 41 46
        36 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4483 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2067_1973 :
    rowColumnCheck integerGrams directData pair2067 1973 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1973
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1973
      46 66 42 62 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2067.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1973
        2067 1973 17 1 19 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 62 66
        100 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3124 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 62 42 66
        117 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3144 ordered_query2880
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 42 62 46
        117 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4464 ordered_query4200
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 42 46
        100 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4484 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2067_1998 :
    rowColumnCheck integerGrams directData pair2067 1998 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair1998
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair1998
      46 66 43 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2067.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair1998
        2067 1998 17 1 19 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 63 66
        96 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3125 ordered_query4287
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 63 43 66
        113 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3145 ordered_query2947
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 43 63 46
        113 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4465 ordered_query4267
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 63 43 46
        96 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4485 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2067_2022 :
    rowColumnCheck integerGrams directData pair2067 2022 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair2022
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair2022
      46 66 44 64 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2067.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair2022
        2067 2022 17 1 19 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 64 66
        34 1 37 29 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 64 44 66
        51 2 23 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3146 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 64 46
        51 2 27 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4466 ordered_query4334
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 44 46
        34 1 39 27 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1587 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2067_2045 :
    rowColumnCheck integerGrams directData pair2067 2045 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair2045
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair2045
      46 66 45 65 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2067.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair2045
        2067 2045 17 1 19 18 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 65 66
        2 1 37 29 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 45 66
        19 2 23 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 65 46
        19 2 27 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4467 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 45 46
        2 1 39 27 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1587 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2067_2067 :
    rowColumnCheck integerGrams directData pair2067 2067 = true := by
  apply row_decoded_column integerGrams directData pair2067 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2067 pair2067
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2067 pair2067
      46 66 46 66 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2067.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2067 pair2067
        2067 2067 17 1 19 19 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2067 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 66 66
        0 0 46 66 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 46 66
        17 1 29 29 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 66 46
        17 1 39 39 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 46 46
        0 0 66 46 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4468 (by decide +kernel))
  · exact scalar065_14

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
