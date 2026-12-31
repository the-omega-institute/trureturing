/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch002.coefficient_1243_2275
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1243_2275 :
    rowColumnCheck integerGrams directData pair1243 2275 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2275
      22 22 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2275
        1243 2275 0 0 22 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 65 65 22
        112 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1539 ordered_query4377
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2277 :
    rowColumnCheck integerGrams directData pair1243 2277 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2277
      22 22 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2277
        1243 2277 0 0 22 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 66 66 22
        114 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1540 ordered_query4444
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1244_0036 :
    rowColumnCheck integerGrams directData pair1244 36 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair0036
    36 pair_query0036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair0036
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair0036
      22 23 0 36 0
      0 0 0 0
      pair_query1244.permutations pair_query0036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair0036
        1244 36 96 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query0036
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 36 23
        66 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1474 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 0 23
        34 1 26 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 36 22
        34 1 10 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 0 22
        66 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_0293 :
    rowColumnCheck integerGrams directData pair1244 293 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair0293
    293 pair_query0293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair0293
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair0293
      22 23 4 35 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1244.permutations pair_query0293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair0293
        1244 293 96 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query0293
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 35 23
        70 2 19 25 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1478 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 4 23
        38 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 35 22
        38 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1545 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 4 22
        70 2 20 8 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1576 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1244_0534 :
    rowColumnCheck integerGrams directData pair1244 534 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair0534
    534 pair_query0534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair0534
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair0534
      22 23 8 34 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1244.permutations pair_query0534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair0534
        1244 534 96 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query0534
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 34 23
        6 2 19 25 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 8 23
        102 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 34 22
        102 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 8 22
        6 2 20 8 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1244_0756 :
    rowColumnCheck integerGrams directData pair1244 756 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair0756
    756 pair_query0756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair0756
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair0756
      22 23 12 30 0
      0 0 0 0
      pair_query1244.permutations pair_query0756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair0756
        1244 756 96 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query0756
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 30 23
        2 1 16 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0670 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 12 23
        98 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 30 22
        98 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 12 22
        2 1 20 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0806 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_0811 :
    rowColumnCheck integerGrams directData pair1244 811 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair0811
    811 pair_query0811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair0811
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair0811
      22 23 13 31 0
      0 0 0 0
      pair_query1244.permutations pair_query0811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair0811
        1244 811 96 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query0811
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 31 23
        10 2 13 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1487 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 13 23
        106 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1505 ordered_query0894
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 13 31 22
        106 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1554 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 13 22
        10 2 20 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_0865 :
    rowColumnCheck integerGrams directData pair1244 865 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair0865
    865 pair_query0865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair0865
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair0865
      22 23 14 32 0
      0 0 0 0
      pair_query1244.permutations pair_query0865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair0865
        1244 865 96 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query0865
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 32 23
        138 2 13 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1488 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 14 23
        234 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query0961
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 14 32 22
        234 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1555 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 14 22
        138 2 20 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_0918 :
    rowColumnCheck integerGrams directData pair1244 918 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair0918
    918 pair_query0918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair0918
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair0918
      22 23 15 33 0
      0 0 0 0
      pair_query1244.permutations pair_query0918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair0918
        1244 918 96 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query0918
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 15 33 23
        130 2 13 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1489 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 33 15 23
        226 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1507 ordered_query1028
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 15 33 22
        226 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1556 ordered_query2233
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 15 22
        130 2 20 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query1027
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_0965 :
    rowColumnCheck integerGrams directData pair1244 965 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair0965
    965 pair_query0965.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair0965
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair0965
      22 23 16 29 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1244.permutations pair_query0965.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair0965
        1244 965 96 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query0965
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 29 23
        64 1 14 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 16 23
        32 1 36 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 29 22
        32 1 20 26 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 16 22
        64 1 5 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0204 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1244_1158 :
    rowColumnCheck integerGrams directData pair1244 1158 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair1158
    1158 pair_query1158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair1158
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair1158
      22 23 20 28 0
      0 0 0 0
      pair_query1244.permutations pair_query1158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair1158
        1244 1158 96 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query1158
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 28 23
        68 1 34 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 20 23
        36 2 27 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 28 22
        36 2 20 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 20 22
        68 1 5 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0224 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_1203 :
    rowColumnCheck integerGrams directData pair1244 1203 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair1203
    1203 pair_query1203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair1203
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair1203
      22 23 21 27 0
      0 0 0 0
      pair_query1244.permutations pair_query1203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair1203
        1244 1203 96 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query1203
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 27 23
        4 1 34 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 21 23
        100 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1501 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 27 22
        100 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 21 22
        4 1 5 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0224 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_1244 :
    rowColumnCheck integerGrams directData pair1244 1244 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair1244
    1244 pair_query1244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair1244
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair1244
      22 23 22 23 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1244.permutations pair_query1244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair1244
        1244 1244 96 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query1244
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 23 23
        0 0 22 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1496 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 22 23
        96 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 23 22
        96 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 22 22
        0 0 23 22 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1563 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1244_1981 :
    rowColumnCheck integerGrams directData pair1244 1981 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair1981
    1981 pair_query1981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair1981
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair1981
      22 23 43 46 0
      0 0 0 0
      pair_query1244.permutations pair_query1981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair1981
        1244 1981 96 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query1981
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 46 23
        3 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1517 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 46 43 23
        99 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1520 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 46 22
        99 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query3104
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 43 22
        3 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_2176 :
    rowColumnCheck integerGrams directData pair1244 2176 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair2176
    2176 pair_query2176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair2176
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair2176
      22 23 53 56 0
      0 0 0 0
      pair_query1244.permutations pair_query2176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair2176
        1244 2176 96 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query2176
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 53 56 23
        19 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1527 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 56 53 23
        115 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1530 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 56 22
        115 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1594 ordered_query3774
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 53 22
        19 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3573
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1244_2271 :
    rowColumnCheck integerGrams directData pair1244 2271 = true := by
  apply row_decoded_column integerGrams directData pair1244 pair2271
    2271 pair_query2271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1244 pair2271
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1244 pair2271
      22 23 63 66 0
      0 0 0 0
      pair_query1244.permutations pair_query2271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1244 pair2271
        1244 2271 96 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1244 pair_query2271
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 66 23
        18 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1537 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 66 63 23
        114 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1540 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 66 22
        114 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1604 ordered_query4444
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 63 22
        18 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1245_0102 :
    rowColumnCheck integerGrams directData pair1245 102 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair0102
    102 pair_query0102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair0102
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair0102
      22 24 1 36 0
      0 0 0 0
      pair_query1245.permutations pair_query0102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair0102
        1245 102 104 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query0102
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 1 36 24
        74 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1475 ordered_query2436
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 1 24
        34 1 26 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 36 22
        34 1 11 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1609 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 36 1 22
        74 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1644 ordered_query0089
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1245_0355 :
    rowColumnCheck integerGrams directData pair1245 355 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair0355
    355 pair_query0355.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair0355
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair0355
      22 24 5 35 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1245.permutations pair_query0355.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair0355
        1245 355 104 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query0355
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 5 35 24
        78 3 13 17 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1479 ordered_query2369
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 5 24
        38 2 23 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 35 22
        38 2 11 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1613 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 35 5 22
        78 3 14 5 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1643 ordered_query0357
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1245_0592 :
    rowColumnCheck integerGrams directData pair1245 592 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair0592
    592 pair_query0592.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair0592
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair0592
      22 24 9 34 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1245.permutations pair_query0592.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair0592
        1245 592 104 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query0592
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 9 34 24
        14 3 13 17 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1483 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 9 24
        102 2 23 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query0627
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 9 34 22
        102 2 11 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1617 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 9 22
        14 3 14 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1642 ordered_query0625
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1245_0757 :
    rowColumnCheck integerGrams directData pair1245 757 = true := by
  apply row_decoded_column integerGrams directData pair1245 pair0757
    757 pair_query0757.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1245 pair0757
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1245 pair0757
      22 24 12 31 0
      0 0 0 0
      pair_query1245.permutations pair_query0757.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1245 pair0757
        1245 757 104 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1245 pair_query0757
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 31 24
        2 1 16 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 12 24
        106 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1505 ordered_query0828
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 12 31 22
        106 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1620 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 12 22
        2 1 21 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0846 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
