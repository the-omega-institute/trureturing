/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch003.coefficient_1873_2243
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Entries039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1873_2243 :
    rowColumnCheck integerGrams directData pair1873 2243 = true := by
  apply row_decoded_column integerGrams directData pair1873 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1873 pair2243
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1873 pair2243
      39 40 59 60 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1873.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1873 pair2243
        1873 2243 8 1 17 19 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1873 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 60 40
        17 1 22 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 60 59 40
        25 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2673 ordered_query3993
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 59 60 39
        25 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2739 ordered_query4059
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 59 39
        17 1 23 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0952 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1874_0006 :
    rowColumnCheck integerGrams directData pair1874 6 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair0006
    6 pair_query0006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair0006
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair0006
      39 41 0 6 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1874.permutations pair_query0006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair0006
        1874 6 140 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query0006
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 6 41
        137 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2613 ordered_query0443
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 0 41
        5 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2619 ordered_query0041
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 0 6 39
        5 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2747 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 6 0 39
        137 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2753 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1874_0073 :
    rowColumnCheck integerGrams directData pair1874 73 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair0073
    73 pair_query0073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair0073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair0073
      39 41 1 7 0
      0 0 0 0
      pair_query1874.permutations pair_query0073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair0073
        1874 73 140 2 5 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query0073
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 7 41
        129 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2614 ordered_query0510
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 7 1 41
        13 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2620 ordered_query0108
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 1 7 39
        13 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2748 ordered_query0508
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 7 1 39
        129 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2754 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1874_0135 :
    rowColumnCheck integerGrams directData pair1874 135 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair0135
    135 pair_query0135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair0135
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair0135
      39 41 2 4 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1874.permutations pair_query0135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair0135
        1874 135 140 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query0135
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 4 41
        1 1 12 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 2 41
        141 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2617 ordered_query0175
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 2 4 39
        141 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2749 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 2 39
        1 1 14 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2751 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0562 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1874_0200 :
    rowColumnCheck integerGrams directData pair1874 200 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair0200
    200 pair_query0200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair0200
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair0200
      39 41 3 5 0
      0 0 0 0
      pair_query1874.permutations pair_query0200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair0200
        1874 200 140 2 5 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query0200
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 3 5 41
        9 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2616 ordered_query0376
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 5 3 41
        133 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2618 ordered_query0242
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 3 5 39
        133 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2750 ordered_query0374
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 5 3 39
        9 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2752 ordered_query0240
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1874_0514 :
    rowColumnCheck integerGrams directData pair1874 514 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair0514
    514 pair_query0514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair0514
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair0514
      39 41 8 14 0
      0 0 0 0
      pair_query1874.permutations pair_query0514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair0514
        1874 514 140 2 5 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query0514
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 14 41
        205 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2621 ordered_query0979
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 8 41
        65 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query0577
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 8 14 39
        65 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2755 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 14 8 39
        205 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2761 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1874_0573 :
    rowColumnCheck integerGrams directData pair1874 573 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair0573
    573 pair_query0573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair0573
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair0573
      39 41 9 15 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1874.permutations pair_query0573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair0573
        1874 573 140 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query0573
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 15 41
        197 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2622 ordered_query1046
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 15 9 41
        73 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2628 ordered_query0644
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 9 15 39
        73 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2756 ordered_query1044
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 15 9 39
        197 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2762 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1874_0627 :
    rowColumnCheck integerGrams directData pair1874 627 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair0627
    627 pair_query0627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair0627
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair0627
      39 41 10 12 0
      0 0 0 0
      pair_query1874.permutations pair_query0627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair0627
        1874 627 140 2 5 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query0627
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 12 41
        69 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 10 41
        201 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query0711
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 10 12 39
        201 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2757 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 10 39
        69 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1874_0684 :
    rowColumnCheck integerGrams directData pair1874 684 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair0684
    684 pair_query0684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair0684
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair0684
      39 41 11 13 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1874.permutations pair_query0684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair0684
        1874 684 140 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query0684
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 11 13 41
        77 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2624 ordered_query0912
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 11 41
        193 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2626 ordered_query0778
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 11 13 39
        193 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2758 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 13 11 39
        77 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2760 ordered_query0776
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1874_1055 :
    rowColumnCheck integerGrams directData pair1874 1055 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair1055
    1055 pair_query1055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair1055
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair1055
      39 41 18 20 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1874.permutations pair_query1055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair1055
        1874 1055 140 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query1055
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 20 41
        3 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2631 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 20 18 41
        143 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2633 ordered_query1247
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 18 20 39
        143 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2765 ordered_query1379
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 18 39
        3 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2767 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1874_1377 :
    rowColumnCheck integerGrams directData pair1874 1377 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair1377
    1377 pair_query1377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair1377
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair1377
      39 41 25 27 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1874.permutations pair_query1377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair1377
        1874 1377 140 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query1377
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 27 41
        35 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2638 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 27 25 41
        175 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2640 ordered_query1716
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 25 27 39
        175 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2772 ordered_query1848
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 25 39
        35 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2774 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1874_1650 :
    rowColumnCheck integerGrams directData pair1874 1650 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair1650
    1650 pair_query1650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair1650
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair1650
      39 41 32 34 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1874.permutations pair_query1650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair1650
        1874 1650 140 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query1650
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 32 34 41
        33 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2645 ordered_query2319
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 34 32 41
        173 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2647 ordered_query2185
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 32 34 39
        173 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2779 ordered_query2317
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 34 32 39
        33 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2781 ordered_query2183
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1874_1874 :
    rowColumnCheck integerGrams directData pair1874 1874 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair1874
    1874 pair_query1874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair1874
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair1874
      39 41 39 41 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1874.permutations pair_query1874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair1874
        1874 1874 140 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query1874
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 41 41
        0 0 39 41 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 39 41
        140 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2654 ordered_query2654
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 39 41 39
        140 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2786 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 39 39
        0 0 41 39 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2786 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1874_2109 :
    rowColumnCheck integerGrams directData pair1874 2109 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair2109
    2109 pair_query2109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair2109
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair2109
      39 41 49 51 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1874.permutations pair_query2109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair2109
        1874 2109 140 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query2109
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 51 41
        16 1 32 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2662 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 49 41
        156 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2664 ordered_query3324
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 49 51 39
        156 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2796 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 49 39
        16 1 34 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2798 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1382 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1874_2244 :
    rowColumnCheck integerGrams directData pair1874 2244 = true := by
  apply row_decoded_column integerGrams directData pair1874 pair2244
    2244 pair_query2244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1874 pair2244
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1874 pair2244
      39 41 59 61 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1874.permutations pair_query2244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1874 pair2244
        1874 2244 140 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1874 pair_query2244
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 61 41
        17 1 22 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2672 ordered_query4128
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 59 41
        157 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2674 ordered_query3994
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 59 61 39
        157 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2806 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 61 59 39
        17 1 24 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2808 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0992 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1875_0010 :
    rowColumnCheck integerGrams directData pair1875 10 = true := by
  apply row_decoded_column integerGrams directData pair1875 pair0010
    10 pair_query0010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1875 pair0010
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1875 pair0010
      39 42 0 10 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1875.permutations pair_query0010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1875 pair0010
        1875 10 204 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1875 pair_query0010
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 10 42
        137 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2613 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 0 42
        69 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2623 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 10 39
        69 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2814 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 0 39
        137 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2824 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1875_0077 :
    rowColumnCheck integerGrams directData pair1875 77 = true := by
  apply row_decoded_column integerGrams directData pair1875 pair0077
    77 pair_query0077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1875 pair0077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1875 pair0077
      39 42 1 11 0
      0 0 0 0
      pair_query1875.permutations pair_query0077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1875 pair0077
        1875 77 204 2 5 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1875 pair_query0077
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 11 42
        129 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2614 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 11 1 42
        77 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2624 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 11 39
        77 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2815 ordered_query0776
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 1 39
        129 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2825 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1875_0139 :
    rowColumnCheck integerGrams directData pair1875 139 = true := by
  apply row_decoded_column integerGrams directData pair1875 pair0139
    139 pair_query0139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1875 pair0139
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1875 pair0139
      39 42 2 8 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1875.permutations pair_query0139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1875 pair0139
        1875 139 204 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1875 pair_query0139
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 8 42
        1 1 12 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 2 42
        205 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2621 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 8 39
        205 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2816 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 2 39
        1 1 15 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2822 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0602 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1875_0204 :
    rowColumnCheck integerGrams directData pair1875 204 = true := by
  apply row_decoded_column integerGrams directData pair1875 pair0204
    204 pair_query0204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1875 pair0204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1875 pair0204
      39 42 3 9 0
      0 0 0 0
      pair_query1875.permutations pair_query0204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1875 pair0204
        1875 204 204 2 5 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1875 pair_query0204
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 3 9 42
        9 2 18 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2616 ordered_query0645
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 3 42
        197 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2622 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 9 39
        197 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2817 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 9 3 39
        9 2 12 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2823 ordered_query0240
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1875_0272 :
    rowColumnCheck integerGrams directData pair1875 272 = true := by
  apply row_decoded_column integerGrams directData pair1875 pair0272
    272 pair_query0272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1875 pair0272
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1875 pair0272
      39 42 4 14 0
      0 0 0 0
      pair_query1875.permutations pair_query0272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1875 pair0272
        1875 272 204 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1875 pair_query0272
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 14 42
        141 3 8 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2617 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 4 42
        65 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 14 39
        65 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 4 39
        141 3 12 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
