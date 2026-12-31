/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch000.coefficient_1150_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1150_0000 :
    rowColumnCheck integerGrams directData pair1150 0 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0000
      20 20 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1150.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0000
        1150 0 0 0 20 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 0 20
        6 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1150_0067 :
    rowColumnCheck integerGrams directData pair1150 67 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0067
      20 20 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1150.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0067
        1150 67 0 0 20 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 1 1 20
        14 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1341 ordered_query0087
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1150_0133 :
    rowColumnCheck integerGrams directData pair1150 133 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0133
      20 20 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1150.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0133
        1150 133 0 0 20 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 2 2 20
        142 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1342 ordered_query0154
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1150_0198 :
    rowColumnCheck integerGrams directData pair1150 198 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0198
      20 20 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1150.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0198
        1150 198 0 0 20 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 3 3 20
        134 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1343 ordered_query0221
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1150_0262 :
    rowColumnCheck integerGrams directData pair1150 262 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0262
      20 20 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1150.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0262
        1150 262 0 0 20 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 4 20
        2 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1344 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1150_0325 :
    rowColumnCheck integerGrams directData pair1150 325 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0325
      20 20 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1150.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0325
        1150 325 0 0 20 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 5 20
        10 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1345 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1150_0387 :
    rowColumnCheck integerGrams directData pair1150 387 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0387
      20 20 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1150.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0387
        1150 387 0 0 20 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 6 20
        138 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1346 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1150_0448 :
    rowColumnCheck integerGrams directData pair1150 448 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0448
      20 20 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1150.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0448
        1150 448 0 0 20 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 7 20
        130 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1347 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1150_0508 :
    rowColumnCheck integerGrams directData pair1150 508 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0508
      20 20 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1150.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0508
        1150 508 0 0 20 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 8 20
        66 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1150_0567 :
    rowColumnCheck integerGrams directData pair1150 567 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0567
      20 20 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0567
        1150 567 0 0 20 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 9 9 20
        74 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1349 ordered_query0623
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_0625 :
    rowColumnCheck integerGrams directData pair1150 625 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0625
      20 20 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0625
        1150 625 0 0 20 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 10 10 20
        202 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1350 ordered_query0690
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_0682 :
    rowColumnCheck integerGrams directData pair1150 682 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0682
      20 20 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0682
        1150 682 0 0 20 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 11 11 20
        194 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1351 ordered_query0757
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_0738 :
    rowColumnCheck integerGrams directData pair1150 738 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0738
      20 20 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1150.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0738
        1150 738 0 0 20 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 12 20
        70 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1150_0793 :
    rowColumnCheck integerGrams directData pair1150 793 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0793
      20 20 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0793
        1150 793 0 0 20 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 13 20
        78 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1353 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_0847 :
    rowColumnCheck integerGrams directData pair1150 847 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0847
      20 20 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0847
        1150 847 0 0 20 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 14 20
        206 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1354 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_0900 :
    rowColumnCheck integerGrams directData pair1150 900 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0900
      20 20 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0900
        1150 900 0 0 20 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 15 20
        198 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1355 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_0952 :
    rowColumnCheck integerGrams directData pair1150 952 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair0952
      20 20 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1150.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair0952
        1150 952 0 0 20 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 16 20
        4 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1356 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1150_1003 :
    rowColumnCheck integerGrams directData pair1150 1003 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1003
      20 20 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1150.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1003
        1150 1003 0 0 20 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 17 20
        12 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1357 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1150_1053 :
    rowColumnCheck integerGrams directData pair1150 1053 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1053
      20 20 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1150.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1053
        1150 1053 0 0 20 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 18 20
        140 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1358 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1150_1102 :
    rowColumnCheck integerGrams directData pair1150 1102 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1102
      20 20 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1150.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1102
        1150 1102 0 0 20 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 19 20
        132 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1359 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1150_1150 :
    rowColumnCheck integerGrams directData pair1150 1150 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1150
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1150
      20 20 20 20 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1150.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1150
        1150 1150 0 0 20 20 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 20 20
        0 0 20 20 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1360 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1150_1197 :
    rowColumnCheck integerGrams directData pair1150 1197 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1197
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1197
      20 20 21 21 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1150.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1197
        1150 1197 0 0 20 21 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 21 20
        64 1 34 24 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1150_1243 :
    rowColumnCheck integerGrams directData pair1150 1243 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1243
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1243
      20 20 22 22 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1150.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1243
        1150 1243 0 0 20 22 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 22 20
        68 1 24 34 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1362 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0994 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1150_1288 :
    rowColumnCheck integerGrams directData pair1150 1288 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1288
      20 20 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1150.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1288
        1150 1288 0 0 20 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 23 20
        36 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1150_1332 :
    rowColumnCheck integerGrams directData pair1150 1332 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1332
      20 20 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1332
        1150 1332 0 0 20 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 24 24 20
        44 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1364 ordered_query1628
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_1375 :
    rowColumnCheck integerGrams directData pair1150 1375 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1375
      20 20 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1375
        1150 1375 0 0 20 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 25 25 20
        172 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1365 ordered_query1695
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_1417 :
    rowColumnCheck integerGrams directData pair1150 1417 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1417
      20 20 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1417
        1150 1417 0 0 20 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 26 26 20
        164 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1366 ordered_query1762
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_1458 :
    rowColumnCheck integerGrams directData pair1150 1458 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1458
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1458
      20 20 27 27 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1150.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1458
        1150 1458 0 0 20 27 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 27 20
        32 1 34 24 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1367 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1150_1498 :
    rowColumnCheck integerGrams directData pair1150 1498 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1498
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1498
      20 20 28 28 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1150.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1498
        1150 1498 0 0 20 28 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 28 20
        96 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1368 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1150_1537 :
    rowColumnCheck integerGrams directData pair1150 1537 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1537
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1537
      20 20 29 29 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1150.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1537
        1150 1537 0 0 20 29 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 29 20
        100 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1369 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1150_1575 :
    rowColumnCheck integerGrams directData pair1150 1575 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1575
      20 20 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1150.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1575
        1150 1575 0 0 20 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 30 20
        38 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1150_1612 :
    rowColumnCheck integerGrams directData pair1150 1612 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1612
      20 20 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1612
        1150 1612 0 0 20 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 31 31 20
        46 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1371 ordered_query2097
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1150_1648 :
    rowColumnCheck integerGrams directData pair1150 1648 = true := by
  apply row_decoded_column integerGrams directData pair1150 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1150 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1150 pair1648
      20 20 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1150.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1150 pair1648
        1150 1648 0 0 20 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1150 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 32 32 20
        174 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1372 ordered_query2164
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
