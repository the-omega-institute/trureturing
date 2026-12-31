/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First034/ColumnBatches/Batch000.coefficient_1717_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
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

theorem coefficient_1717_0000 :
    rowColumnCheck integerGrams directData pair1717 0 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0000
      34 34 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1717.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0000
        1717 0 0 0 34 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 0 0 34
        36 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2278 ordered_query0034
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1717_0067 :
    rowColumnCheck integerGrams directData pair1717 67 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0067
      34 34 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1717.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0067
        1717 67 0 0 34 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 1 1 34
        44 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2279 ordered_query0101
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1717_0133 :
    rowColumnCheck integerGrams directData pair1717 133 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0133
      34 34 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1717.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0133
        1717 133 0 0 34 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 2 2 34
        172 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2280 ordered_query0168
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1717_0198 :
    rowColumnCheck integerGrams directData pair1717 198 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0198
      34 34 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1717.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0198
        1717 198 0 0 34 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 3 3 34
        164 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2281 ordered_query0235
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1717_0262 :
    rowColumnCheck integerGrams directData pair1717 262 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0262
      34 34 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1717.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0262
        1717 262 0 0 34 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 4 34
        32 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2282 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1717_0325 :
    rowColumnCheck integerGrams directData pair1717 325 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0325
      34 34 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1717.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0325
        1717 325 0 0 34 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 5 5 34
        40 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2283 ordered_query0369
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1717_0387 :
    rowColumnCheck integerGrams directData pair1717 387 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0387
      34 34 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1717.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0387
        1717 387 0 0 34 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 6 6 34
        168 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2284 ordered_query0436
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1717_0448 :
    rowColumnCheck integerGrams directData pair1717 448 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0448
      34 34 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1717.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0448
        1717 448 0 0 34 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 7 7 34
        160 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2285 ordered_query0503
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1717_0508 :
    rowColumnCheck integerGrams directData pair1717 508 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0508
      34 34 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1717.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0508
        1717 508 0 0 34 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 8 8 34
        96 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2286 ordered_query0570
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1717_0567 :
    rowColumnCheck integerGrams directData pair1717 567 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0567
      34 34 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0567
        1717 567 0 0 34 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 9 9 34
        104 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2287 ordered_query0637
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_0625 :
    rowColumnCheck integerGrams directData pair1717 625 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0625
      34 34 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0625
        1717 625 0 0 34 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 10 10 34
        232 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2288 ordered_query0704
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_0682 :
    rowColumnCheck integerGrams directData pair1717 682 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0682
      34 34 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0682
        1717 682 0 0 34 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 11 11 34
        224 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2289 ordered_query0771
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_0738 :
    rowColumnCheck integerGrams directData pair1717 738 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0738
      34 34 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1717.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0738
        1717 738 0 0 34 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 12 12 34
        100 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2290 ordered_query0838
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1717_0793 :
    rowColumnCheck integerGrams directData pair1717 793 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0793
      34 34 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0793
        1717 793 0 0 34 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 13 13 34
        108 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2291 ordered_query0905
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_0847 :
    rowColumnCheck integerGrams directData pair1717 847 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0847
      34 34 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0847
        1717 847 0 0 34 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 14 14 34
        236 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2292 ordered_query0972
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_0900 :
    rowColumnCheck integerGrams directData pair1717 900 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0900
      34 34 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0900
        1717 900 0 0 34 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 15 15 34
        228 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2293 ordered_query1039
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_0952 :
    rowColumnCheck integerGrams directData pair1717 952 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair0952
      34 34 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1717.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair0952
        1717 952 0 0 34 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 16 16 34
        38 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2294 ordered_query1106
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1717_1003 :
    rowColumnCheck integerGrams directData pair1717 1003 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1003
      34 34 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1003
        1717 1003 0 0 34 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 17 17 34
        46 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2295 ordered_query1173
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_1053 :
    rowColumnCheck integerGrams directData pair1717 1053 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1053
      34 34 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1053
        1717 1053 0 0 34 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 18 18 34
        174 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2296 ordered_query1240
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_1102 :
    rowColumnCheck integerGrams directData pair1717 1102 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1102
      34 34 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1102
        1717 1102 0 0 34 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 19 19 34
        166 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2297 ordered_query1307
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_1150 :
    rowColumnCheck integerGrams directData pair1717 1150 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1150
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1150
      34 34 20 20 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1717.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1150
        1717 1150 0 0 34 20 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 20 34
        34 1 34 24 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2298 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1717_1197 :
    rowColumnCheck integerGrams directData pair1717 1197 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1197
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1197
      34 34 21 21 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1717.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1197
        1717 1197 0 0 34 21 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 21 21 34
        98 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2299 ordered_query1441
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1717_1243 :
    rowColumnCheck integerGrams directData pair1717 1243 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1243
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1243
      34 34 22 22 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1717.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1243
        1717 1243 0 0 34 22 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 22 22 34
        102 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2300 ordered_query1508
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1717_1288 :
    rowColumnCheck integerGrams directData pair1717 1288 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1288
      34 34 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1717.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1288
        1717 1288 0 0 34 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 23 34
        6 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2301 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1717_1332 :
    rowColumnCheck integerGrams directData pair1717 1332 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1332
      34 34 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1332
        1717 1332 0 0 34 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 24 24 34
        14 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2302 ordered_query1642
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_1375 :
    rowColumnCheck integerGrams directData pair1717 1375 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1375
      34 34 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1375
        1717 1375 0 0 34 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 25 25 34
        142 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2303 ordered_query1709
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_1417 :
    rowColumnCheck integerGrams directData pair1717 1417 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1417
      34 34 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1717.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1417
        1717 1417 0 0 34 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 26 26 34
        134 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2304 ordered_query1776
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1717_1458 :
    rowColumnCheck integerGrams directData pair1717 1458 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1458
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1458
      34 34 27 27 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1717.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1458
        1717 1458 0 0 34 27 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 27 34
        2 1 34 24 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2305 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1384 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1717_1498 :
    rowColumnCheck integerGrams directData pair1717 1498 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1498
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1498
      34 34 28 28 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1717.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1498
        1717 1498 0 0 34 28 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 28 28 34
        66 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2306 ordered_query1910
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1717_1537 :
    rowColumnCheck integerGrams directData pair1717 1537 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1537
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1537
      34 34 29 29 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1717.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1537
        1717 1537 0 0 34 29 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 29 29 34
        70 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2307 ordered_query1977
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1717_1575 :
    rowColumnCheck integerGrams directData pair1717 1575 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1575
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1575
      34 34 30 30 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1717.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1575
        1717 1575 0 0 34 30 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 30 34
        4 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2308 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1717_1612 :
    rowColumnCheck integerGrams directData pair1717 1612 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1612
      34 34 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1717.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1612
        1717 1612 0 0 34 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 31 31 34
        12 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2309 ordered_query2111
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1717_1648 :
    rowColumnCheck integerGrams directData pair1717 1648 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1648
      34 34 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1717.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1648
        1717 1648 0 0 34 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 32 32 34
        140 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2310 ordered_query2178
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1717_1683 :
    rowColumnCheck integerGrams directData pair1717 1683 = true := by
  apply row_decoded_column integerGrams directData pair1717 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1717 pair1683
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1717 pair1683
      34 34 33 33 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1717.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1717 pair1683
        1717 1683 0 0 34 33 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1717 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 33 33 34
        132 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2311 ordered_query2245
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
