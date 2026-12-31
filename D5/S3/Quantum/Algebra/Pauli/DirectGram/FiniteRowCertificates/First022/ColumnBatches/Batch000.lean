/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch000.coefficient_1243_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1243_0000 :
    rowColumnCheck integerGrams directData pair1243 0 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0000
      22 22 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1243.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0000
        1243 0 0 0 22 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 0 22
        66 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1474 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1243_0067 :
    rowColumnCheck integerGrams directData pair1243 67 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0067
      22 22 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1243.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0067
        1243 67 0 0 22 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 1 1 22
        74 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1475 ordered_query0089
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1243_0133 :
    rowColumnCheck integerGrams directData pair1243 133 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0133
      22 22 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1243.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0133
        1243 133 0 0 22 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 2 22
        202 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1476 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1243_0198 :
    rowColumnCheck integerGrams directData pair1243 198 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0198
      22 22 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1243.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0198
        1243 198 0 0 22 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 3 3 22
        194 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1477 ordered_query0223
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1243_0262 :
    rowColumnCheck integerGrams directData pair1243 262 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0262
      22 22 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1243.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0262
        1243 262 0 0 22 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 4 22
        70 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1478 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1243_0325 :
    rowColumnCheck integerGrams directData pair1243 325 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0325
      22 22 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0325
        1243 325 0 0 22 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 5 5 22
        78 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1479 ordered_query0357
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_0387 :
    rowColumnCheck integerGrams directData pair1243 387 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0387
      22 22 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0387
        1243 387 0 0 22 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 6 22
        206 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1480 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_0448 :
    rowColumnCheck integerGrams directData pair1243 448 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0448
      22 22 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0448
        1243 448 0 0 22 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 7 7 22
        198 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1481 ordered_query0491
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_0508 :
    rowColumnCheck integerGrams directData pair1243 508 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0508
      22 22 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1243.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0508
        1243 508 0 0 22 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 8 22
        6 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1243_0567 :
    rowColumnCheck integerGrams directData pair1243 567 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0567
      22 22 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0567
        1243 567 0 0 22 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 9 9 22
        14 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1483 ordered_query0625
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_0625 :
    rowColumnCheck integerGrams directData pair1243 625 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0625
      22 22 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0625
        1243 625 0 0 22 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 10 22
        142 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1484 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_0682 :
    rowColumnCheck integerGrams directData pair1243 682 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0682
      22 22 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0682
        1243 682 0 0 22 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 11 11 22
        134 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1485 ordered_query0759
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_0738 :
    rowColumnCheck integerGrams directData pair1243 738 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0738
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0738
      22 22 12 12 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1243.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0738
        1243 738 0 0 22 12 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 12 22
        2 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1486 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1243_0793 :
    rowColumnCheck integerGrams directData pair1243 793 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0793
      22 22 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0793
        1243 793 0 0 22 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 13 22
        10 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1487 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_0847 :
    rowColumnCheck integerGrams directData pair1243 847 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0847
      22 22 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0847
        1243 847 0 0 22 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 14 22
        138 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1488 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_0900 :
    rowColumnCheck integerGrams directData pair1243 900 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0900
      22 22 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0900
        1243 900 0 0 22 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 15 15 22
        130 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1489 ordered_query1027
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_0952 :
    rowColumnCheck integerGrams directData pair1243 952 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair0952
      22 22 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1243.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair0952
        1243 952 0 0 22 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 16 22
        64 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1490 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1243_1003 :
    rowColumnCheck integerGrams directData pair1243 1003 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1003
      22 22 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1003
        1243 1003 0 0 22 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 17 22
        72 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1491 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_1053 :
    rowColumnCheck integerGrams directData pair1243 1053 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1053
      22 22 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1053
        1243 1053 0 0 22 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 18 22
        200 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1492 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_1102 :
    rowColumnCheck integerGrams directData pair1243 1102 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1102
      22 22 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1102
        1243 1102 0 0 22 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 19 22
        192 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1493 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_1150 :
    rowColumnCheck integerGrams directData pair1243 1150 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1150
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1150
      22 22 20 20 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1243.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1150
        1243 1150 0 0 22 20 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 20 22
        68 1 34 24 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1494 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1243_1197 :
    rowColumnCheck integerGrams directData pair1243 1197 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1197
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1197
      22 22 21 21 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1243.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1197
        1243 1197 0 0 22 21 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 21 22
        4 1 34 24 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1495 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1243_1243 :
    rowColumnCheck integerGrams directData pair1243 1243 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1243
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1243
      22 22 22 22 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1243.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1243
        1243 1243 0 0 22 22 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 22 22
        0 0 22 22 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1496 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1243_1288 :
    rowColumnCheck integerGrams directData pair1243 1288 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1288
      22 22 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1243.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1288
        1243 1288 0 0 22 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 23 22
        96 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1243_1332 :
    rowColumnCheck integerGrams directData pair1243 1332 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1332
      22 22 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1332
        1243 1332 0 0 22 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 24 24 22
        104 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1498 ordered_query1630
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_1375 :
    rowColumnCheck integerGrams directData pair1243 1375 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1375
      22 22 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1375
        1243 1375 0 0 22 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 25 25 22
        232 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1499 ordered_query1697
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_1417 :
    rowColumnCheck integerGrams directData pair1243 1417 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1417
      22 22 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1417
        1243 1417 0 0 22 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 26 26 22
        224 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1500 ordered_query1764
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_1458 :
    rowColumnCheck integerGrams directData pair1243 1458 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1458
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1458
      22 22 27 27 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1243.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1458
        1243 1458 0 0 22 27 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 27 22
        100 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1501 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1243_1498 :
    rowColumnCheck integerGrams directData pair1243 1498 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1498
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1498
      22 22 28 28 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1243.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1498
        1243 1498 0 0 22 28 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 28 22
        36 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1502 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1243_1537 :
    rowColumnCheck integerGrams directData pair1243 1537 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1537
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1537
      22 22 29 29 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1243.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1537
        1243 1537 0 0 22 29 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 29 22
        32 1 36 26 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1243_1575 :
    rowColumnCheck integerGrams directData pair1243 1575 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1575
      22 22 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1243.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1575
        1243 1575 0 0 22 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 30 22
        98 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1243_1612 :
    rowColumnCheck integerGrams directData pair1243 1612 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1612
      22 22 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1612
        1243 1612 0 0 22 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 31 22
        106 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1505 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_1648 :
    rowColumnCheck integerGrams directData pair1243 1648 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1648
      22 22 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1648
        1243 1648 0 0 22 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 32 22
        234 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_1683 :
    rowColumnCheck integerGrams directData pair1243 1683 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1683
      22 22 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1683
        1243 1683 0 0 22 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 33 33 22
        226 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1507 ordered_query2233
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
