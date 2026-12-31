/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2125_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/Columns00.coefficient_2125_0000
   digest: Exact coefficient_2125_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2125_0000 :
    rowColumnCheck integerGrams directData pair2125 0 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0000
      50 50 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2125.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0000
        2125 0 0 0 50 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 0 50
        145 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3350 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2125_0067 :
    rowColumnCheck integerGrams directData pair2125 67 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0067
      50 50 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2125.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0067
        2125 67 0 0 50 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 1 50
        153 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2125_0133 :
    rowColumnCheck integerGrams directData pair2125 133 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0133
      50 50 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2125.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0133
        2125 133 0 0 50 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 2 50
        25 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3352 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2125_0198 :
    rowColumnCheck integerGrams directData pair2125 198 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0198
      50 50 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2125.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0198
        2125 198 0 0 50 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 3 50
        17 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3353 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2125_0262 :
    rowColumnCheck integerGrams directData pair2125 262 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0262
      50 50 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2125.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0262
        2125 262 0 0 50 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 4 4 50
        149 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3354 ordered_query0318
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2125_0325 :
    rowColumnCheck integerGrams directData pair2125 325 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0325
      50 50 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0325
        2125 325 0 0 50 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 5 5 50
        157 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3355 ordered_query0385
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_0387 :
    rowColumnCheck integerGrams directData pair2125 387 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0387
      50 50 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0387
        2125 387 0 0 50 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 6 6 50
        29 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3356 ordered_query0452
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_0448 :
    rowColumnCheck integerGrams directData pair2125 448 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0448
      50 50 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0448
        2125 448 0 0 50 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 7 50
        21 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3357 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_0508 :
    rowColumnCheck integerGrams directData pair2125 508 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0508
      50 50 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2125.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0508
        2125 508 0 0 50 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 8 8 50
        213 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3358 ordered_query0586
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2125_0567 :
    rowColumnCheck integerGrams directData pair2125 567 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0567
      50 50 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0567
        2125 567 0 0 50 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 9 9 50
        221 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3359 ordered_query0653
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_0625 :
    rowColumnCheck integerGrams directData pair2125 625 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0625
      50 50 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0625
        2125 625 0 0 50 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 10 10 50
        93 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3360 ordered_query0720
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_0682 :
    rowColumnCheck integerGrams directData pair2125 682 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0682
      50 50 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0682
        2125 682 0 0 50 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 11 50
        85 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3361 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
