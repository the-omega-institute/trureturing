/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch000.coefficient_1197_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1197_0000 :
    rowColumnCheck integerGrams directData pair1197 0 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0000
      21 21 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1197.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0000
        1197 0 0 0 21 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 0 21
        70 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1197_0067 :
    rowColumnCheck integerGrams directData pair1197 67 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0067
      21 21 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0067
        1197 67 0 0 21 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 1 21
        78 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1408 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0133 :
    rowColumnCheck integerGrams directData pair1197 133 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0133
      21 21 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0133
        1197 133 0 0 21 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 2 21
        206 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1409 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0198 :
    rowColumnCheck integerGrams directData pair1197 198 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0198
      21 21 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0198
        1197 198 0 0 21 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 3 21
        198 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1410 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0262 :
    rowColumnCheck integerGrams directData pair1197 262 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0262
      21 21 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0262
        1197 262 0 0 21 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 4 21
        66 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1197_0325 :
    rowColumnCheck integerGrams directData pair1197 325 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0325
      21 21 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0325
        1197 325 0 0 21 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 5 21
        74 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1412 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0387 :
    rowColumnCheck integerGrams directData pair1197 387 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0387
      21 21 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0387
        1197 387 0 0 21 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 6 21
        202 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1413 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0448 :
    rowColumnCheck integerGrams directData pair1197 448 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0448
      21 21 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0448
        1197 448 0 0 21 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 7 21
        194 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1414 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0508 :
    rowColumnCheck integerGrams directData pair1197 508 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0508
      21 21 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1197.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0508
        1197 508 0 0 21 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 8 21
        2 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1415 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1197_0567 :
    rowColumnCheck integerGrams directData pair1197 567 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0567
      21 21 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0567
        1197 567 0 0 21 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 9 21
        10 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1416 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_0625 :
    rowColumnCheck integerGrams directData pair1197 625 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0625
      21 21 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0625
        1197 625 0 0 21 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 10 21
        138 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_0682 :
    rowColumnCheck integerGrams directData pair1197 682 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0682
      21 21 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0682
        1197 682 0 0 21 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 11 21
        130 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_0738 :
    rowColumnCheck integerGrams directData pair1197 738 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0738
      21 21 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0738
        1197 738 0 0 21 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 12 21
        6 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1197_0793 :
    rowColumnCheck integerGrams directData pair1197 793 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0793
      21 21 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0793
        1197 793 0 0 21 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 13 21
        14 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1420 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0847 :
    rowColumnCheck integerGrams directData pair1197 847 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0847
      21 21 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0847
        1197 847 0 0 21 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 14 21
        142 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0900 :
    rowColumnCheck integerGrams directData pair1197 900 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0900
      21 21 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0900
        1197 900 0 0 21 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 15 21
        134 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0952 :
    rowColumnCheck integerGrams directData pair1197 952 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0952
      21 21 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1197.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0952
        1197 952 0 0 21 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 16 21
        68 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1197_1003 :
    rowColumnCheck integerGrams directData pair1197 1003 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1003
      21 21 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1003
        1197 1003 0 0 21 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 17 21
        76 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1424 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_1053 :
    rowColumnCheck integerGrams directData pair1197 1053 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1053
      21 21 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1053
        1197 1053 0 0 21 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 18 21
        204 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1425 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_1102 :
    rowColumnCheck integerGrams directData pair1197 1102 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1102
      21 21 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1102
        1197 1102 0 0 21 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 19 21
        196 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1426 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_1150 :
    rowColumnCheck integerGrams directData pair1197 1150 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1150
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1150
      21 21 20 20 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1197.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1150
        1197 1150 0 0 21 20 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 20 21
        64 1 24 34 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0994 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1197_1197 :
    rowColumnCheck integerGrams directData pair1197 1197 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1197
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1197
      21 21 21 21 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1197.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1197
        1197 1197 0 0 21 21 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 21 21
        0 0 21 21 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1428 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1197_1243 :
    rowColumnCheck integerGrams directData pair1197 1243 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1243
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1243
      21 21 22 22 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1197.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1243
        1197 1243 0 0 21 22 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 22 21
        4 1 24 34 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0994 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1197_1288 :
    rowColumnCheck integerGrams directData pair1197 1288 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1288
      21 21 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1288
        1197 1288 0 0 21 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 23 21
        100 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1197_1332 :
    rowColumnCheck integerGrams directData pair1197 1332 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1332
      21 21 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1332
        1197 1332 0 0 21 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 24 21
        108 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1375 :
    rowColumnCheck integerGrams directData pair1197 1375 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1375
      21 21 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1375
        1197 1375 0 0 21 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 25 21
        236 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1417 :
    rowColumnCheck integerGrams directData pair1197 1417 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1417
      21 21 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1417
        1197 1417 0 0 21 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 26 21
        228 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1458 :
    rowColumnCheck integerGrams directData pair1197 1458 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1458
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1458
      21 21 27 27 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1197.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1458
        1197 1458 0 0 21 27 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 27 21
        96 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1197_1498 :
    rowColumnCheck integerGrams directData pair1197 1498 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1498
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1498
      21 21 28 28 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1197.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1498
        1197 1498 0 0 21 28 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 28 21
        32 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1197_1537 :
    rowColumnCheck integerGrams directData pair1197 1537 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1537
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1537
      21 21 29 29 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1197.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1537
        1197 1537 0 0 21 29 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 29 21
        36 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1197_1575 :
    rowColumnCheck integerGrams directData pair1197 1575 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1575
      21 21 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1575
        1197 1575 0 0 21 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 30 21
        102 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1197_1612 :
    rowColumnCheck integerGrams directData pair1197 1612 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1612
      21 21 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1612
        1197 1612 0 0 21 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 31 21
        110 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1648 :
    rowColumnCheck integerGrams directData pair1197 1648 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1648
      21 21 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1648
        1197 1648 0 0 21 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 32 21
        238 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
