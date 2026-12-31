/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2142_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/Columns00.coefficient_2142_0000
   digest: Exact coefficient_2142_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2142_0000 :
    rowColumnCheck integerGrams directData pair2142 0 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0000
      51 51 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2142.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0000
        2142 0 0 0 51 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 0 51
        21 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2142_0067 :
    rowColumnCheck integerGrams directData pair2142 67 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0067
      51 51 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2142.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0067
        2142 67 0 0 51 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 1 1 51
        29 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3418 ordered_query0118
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2142_0133 :
    rowColumnCheck integerGrams directData pair2142 133 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0133
      51 51 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2142.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0133
        2142 133 0 0 51 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 2 2 51
        157 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3419 ordered_query0185
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2142_0198 :
    rowColumnCheck integerGrams directData pair2142 198 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0198
      51 51 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2142.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0198
        2142 198 0 0 51 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 3 3 51
        149 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3420 ordered_query0252
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2142_0262 :
    rowColumnCheck integerGrams directData pair2142 262 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0262
      51 51 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2142.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0262
        2142 262 0 0 51 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 4 51
        17 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3421 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2142_0325 :
    rowColumnCheck integerGrams directData pair2142 325 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0325
      51 51 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2142.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0325
        2142 325 0 0 51 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 5 5 51
        25 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3422 ordered_query0386
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2142_0387 :
    rowColumnCheck integerGrams directData pair2142 387 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0387
      51 51 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2142.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0387
        2142 387 0 0 51 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 6 51
        153 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3423 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2142_0448 :
    rowColumnCheck integerGrams directData pair2142 448 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0448
      51 51 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2142.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0448
        2142 448 0 0 51 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 7 51
        145 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3424 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2142_0508 :
    rowColumnCheck integerGrams directData pair2142 508 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0508
      51 51 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2142.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0508
        2142 508 0 0 51 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 8 51
        81 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3425 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2142_0567 :
    rowColumnCheck integerGrams directData pair2142 567 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0567
      51 51 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0567
        2142 567 0 0 51 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 9 9 51
        89 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3426 ordered_query0654
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_0625 :
    rowColumnCheck integerGrams directData pair2142 625 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0625
      51 51 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0625
        2142 625 0 0 51 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 10 10 51
        217 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3427 ordered_query0721
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_0682 :
    rowColumnCheck integerGrams directData pair2142 682 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0682
      51 51 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0682
        2142 682 0 0 51 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 11 11 51
        209 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3428 ordered_query0788
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
