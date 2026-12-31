/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/ColumnBatches/Batch000.coefficient_1102_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1102_0000 :
    rowColumnCheck integerGrams directData pair1102 0 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0000
      19 19 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1102.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0000
        1102 0 0 0 19 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 0 0 19
        130 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1273 ordered_query0019
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1102_0067 :
    rowColumnCheck integerGrams directData pair1102 67 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0067
      19 19 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1102.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0067
        1102 67 0 0 19 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 1 19
        138 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1102_0133 :
    rowColumnCheck integerGrams directData pair1102 133 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0133
      19 19 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1102.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0133
        1102 133 0 0 19 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 2 19
        10 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1102_0198 :
    rowColumnCheck integerGrams directData pair1102 198 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0198
      19 19 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1102.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0198
        1102 198 0 0 19 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 3 19
        2 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1102_0262 :
    rowColumnCheck integerGrams directData pair1102 262 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0262
      19 19 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1102.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0262
        1102 262 0 0 19 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 4 4 19
        134 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1277 ordered_query0287
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1102_0325 :
    rowColumnCheck integerGrams directData pair1102 325 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0325
      19 19 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0325
        1102 325 0 0 19 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 5 5 19
        142 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1278 ordered_query0354
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_0387 :
    rowColumnCheck integerGrams directData pair1102 387 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0387
      19 19 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0387
        1102 387 0 0 19 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 6 6 19
        14 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1279 ordered_query0421
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_0448 :
    rowColumnCheck integerGrams directData pair1102 448 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0448
      19 19 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0448
        1102 448 0 0 19 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 7 19
        6 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1280 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_0508 :
    rowColumnCheck integerGrams directData pair1102 508 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0508
      19 19 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1102.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0508
        1102 508 0 0 19 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 8 8 19
        198 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1281 ordered_query0555
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1102_0567 :
    rowColumnCheck integerGrams directData pair1102 567 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0567
      19 19 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0567
        1102 567 0 0 19 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 9 19
        206 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1282 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_0625 :
    rowColumnCheck integerGrams directData pair1102 625 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0625
      19 19 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0625
        1102 625 0 0 19 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 10 10 19
        78 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1283 ordered_query0689
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_0682 :
    rowColumnCheck integerGrams directData pair1102 682 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0682
      19 19 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0682
        1102 682 0 0 19 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 11 19
        70 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1284 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_0738 :
    rowColumnCheck integerGrams directData pair1102 738 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0738
      19 19 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1102.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0738
        1102 738 0 0 19 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 12 12 19
        194 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1285 ordered_query0823
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1102_0793 :
    rowColumnCheck integerGrams directData pair1102 793 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0793
      19 19 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0793
        1102 793 0 0 19 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 13 19
        202 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1286 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_0847 :
    rowColumnCheck integerGrams directData pair1102 847 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0847
      19 19 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0847
        1102 847 0 0 19 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 14 14 19
        74 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1287 ordered_query0957
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_0900 :
    rowColumnCheck integerGrams directData pair1102 900 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0900
      19 19 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0900
        1102 900 0 0 19 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 15 19
        66 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1288 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_0952 :
    rowColumnCheck integerGrams directData pair1102 952 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair0952
      19 19 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1102.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair0952
        1102 952 0 0 19 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 16 19
        128 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1289 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1102_1003 :
    rowColumnCheck integerGrams directData pair1102 1003 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1003
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1003
      19 19 17 17 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1102.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1003
        1102 1003 0 0 19 17 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 17 19
        136 1 34 24 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1290 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1102_1053 :
    rowColumnCheck integerGrams directData pair1102 1053 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1053
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1053
      19 19 18 18 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1102.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1053
        1102 1053 0 0 19 18 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 18 19
        8 1 34 24 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1291 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1102_1102 :
    rowColumnCheck integerGrams directData pair1102 1102 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1102
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1102
      19 19 19 19 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1102.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1102
        1102 1102 0 0 19 19 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 19 19
        0 0 19 19 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1292 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1102_1150 :
    rowColumnCheck integerGrams directData pair1102 1150 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1150
      19 19 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1150
        1102 1150 0 0 19 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 20 19
        132 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1293 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_1197 :
    rowColumnCheck integerGrams directData pair1102 1197 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1197
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1197
      19 19 21 21 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1197
        1102 1197 0 0 19 21 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 21 19
        196 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1294 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_1243 :
    rowColumnCheck integerGrams directData pair1102 1243 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1243
      19 19 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1243
        1102 1243 0 0 19 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 22 19
        192 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1295 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_1288 :
    rowColumnCheck integerGrams directData pair1102 1288 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1288
      19 19 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1102.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1288
        1102 1288 0 0 19 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 23 23 19
        160 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1296 ordered_query1560
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1102_1332 :
    rowColumnCheck integerGrams directData pair1102 1332 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1332
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1332
      19 19 24 24 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1102.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1332
        1102 1332 0 0 19 24 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 24 19
        168 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1102_1375 :
    rowColumnCheck integerGrams directData pair1102 1375 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1375
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1375
      19 19 25 25 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1102.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1375
        1102 1375 0 0 19 25 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 25 19
        40 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1298 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1102_1417 :
    rowColumnCheck integerGrams directData pair1102 1417 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1417
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1417
      19 19 26 26 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1102.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1417
        1102 1417 0 0 19 26 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 26 19
        32 1 33 23 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1299 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1102_1458 :
    rowColumnCheck integerGrams directData pair1102 1458 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1458
      19 19 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1458
        1102 1458 0 0 19 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 27 27 19
        164 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1300 ordered_query1828
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1498 :
    rowColumnCheck integerGrams directData pair1102 1498 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1498
      19 19 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1498
        1102 1498 0 0 19 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 28 28 19
        228 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1301 ordered_query1895
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1537 :
    rowColumnCheck integerGrams directData pair1102 1537 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1537
      19 19 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1537
        1102 1537 0 0 19 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 29 29 19
        224 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1302 ordered_query1962
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1575 :
    rowColumnCheck integerGrams directData pair1102 1575 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1575
      19 19 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1102.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1575
        1102 1575 0 0 19 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 30 19
        162 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1102_1612 :
    rowColumnCheck integerGrams directData pair1102 1612 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1612
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1612
      19 19 31 31 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1102.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1612
        1102 1612 0 0 19 31 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 31 19
        170 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1304 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1102_1648 :
    rowColumnCheck integerGrams directData pair1102 1648 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1648
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1648
      19 19 32 32 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1102.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1648
        1102 1648 0 0 19 32 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 32 19
        42 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1305 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
