/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059/ColumnBatches/Batch000.coefficient_2242_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2242_0000 :
    rowColumnCheck integerGrams directData pair2242 0 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0000
      59 59 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2242.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0000
        2242 0 0 0 59 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3953 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 0 59
        152 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3953 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2242_0067 :
    rowColumnCheck integerGrams directData pair2242 67 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0067
      59 59 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2242.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0067
        2242 67 0 0 59 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3954 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 1 59
        144 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2242_0133 :
    rowColumnCheck integerGrams directData pair2242 133 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0133
      59 59 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2242.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0133
        2242 133 0 0 59 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3955 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 2 59
        16 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3955 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2242_0198 :
    rowColumnCheck integerGrams directData pair2242 198 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0198
      59 59 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2242.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0198
        2242 198 0 0 59 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3956 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 3 59
        24 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2242_0262 :
    rowColumnCheck integerGrams directData pair2242 262 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0262
      59 59 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2242.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0262
        2242 262 0 0 59 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3957 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 4 4 59
        156 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3957 ordered_query0327
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2242_0325 :
    rowColumnCheck integerGrams directData pair2242 325 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0325
      59 59 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0325
        2242 325 0 0 59 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3958 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 5 5 59
        148 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3958 ordered_query0394
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_0387 :
    rowColumnCheck integerGrams directData pair2242 387 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0387
      59 59 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0387
        2242 387 0 0 59 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3959 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 6 59
        20 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3959 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_0448 :
    rowColumnCheck integerGrams directData pair2242 448 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0448
      59 59 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0448
        2242 448 0 0 59 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3960 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 7 7 59
        28 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3960 ordered_query0528
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_0508 :
    rowColumnCheck integerGrams directData pair2242 508 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0508
      59 59 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2242.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0508
        2242 508 0 0 59 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3961 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 8 8 59
        220 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3961 ordered_query0595
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2242_0567 :
    rowColumnCheck integerGrams directData pair2242 567 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0567
      59 59 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0567
        2242 567 0 0 59 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3962 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 9 9 59
        212 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3962 ordered_query0662
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_0625 :
    rowColumnCheck integerGrams directData pair2242 625 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0625
      59 59 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0625
        2242 625 0 0 59 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3963 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 10 10 59
        84 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3963 ordered_query0729
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_0682 :
    rowColumnCheck integerGrams directData pair2242 682 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0682
      59 59 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0682
        2242 682 0 0 59 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3964 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 11 11 59
        92 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3964 ordered_query0796
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_0738 :
    rowColumnCheck integerGrams directData pair2242 738 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0738
      59 59 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2242.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0738
        2242 738 0 0 59 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 12 12 59
        216 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3965 ordered_query0863
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2242_0793 :
    rowColumnCheck integerGrams directData pair2242 793 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0793
      59 59 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0793
        2242 793 0 0 59 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 13 13 59
        208 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3966 ordered_query0930
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_0847 :
    rowColumnCheck integerGrams directData pair2242 847 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0847
      59 59 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0847
        2242 847 0 0 59 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 14 59
        80 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3967 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_0900 :
    rowColumnCheck integerGrams directData pair2242 900 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0900
      59 59 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0900
        2242 900 0 0 59 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3968 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 15 15 59
        88 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3968 ordered_query1064
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_0952 :
    rowColumnCheck integerGrams directData pair2242 952 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair0952
      59 59 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2242.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair0952
        2242 952 0 0 59 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3969 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 16 59
        154 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3969 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2242_1003 :
    rowColumnCheck integerGrams directData pair2242 1003 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1003
      59 59 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1003
        2242 1003 0 0 59 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3970 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 17 59
        146 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_1053 :
    rowColumnCheck integerGrams directData pair2242 1053 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1053
      59 59 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1053
        2242 1053 0 0 59 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3971 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 18 59
        18 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3971 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_1102 :
    rowColumnCheck integerGrams directData pair2242 1102 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1102
      59 59 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1102
        2242 1102 0 0 59 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3972 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 19 59
        26 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3972 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_1150 :
    rowColumnCheck integerGrams directData pair2242 1150 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1150
      59 59 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1150
        2242 1150 0 0 59 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3973 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 20 20 59
        158 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3973 ordered_query1399
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1197 :
    rowColumnCheck integerGrams directData pair2242 1197 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1197
      59 59 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1197
        2242 1197 0 0 59 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3974 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 21 21 59
        222 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3974 ordered_query1466
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1243 :
    rowColumnCheck integerGrams directData pair2242 1243 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1243
      59 59 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1243
        2242 1243 0 0 59 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3975 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 22 22 59
        218 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3975 ordered_query1533
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1288 :
    rowColumnCheck integerGrams directData pair2242 1288 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1288
      59 59 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2242.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1288
        2242 1288 0 0 59 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3976 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 23 59
        186 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3976 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2242_1332 :
    rowColumnCheck integerGrams directData pair2242 1332 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1332
      59 59 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1332
        2242 1332 0 0 59 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3977 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 24 59
        178 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_1375 :
    rowColumnCheck integerGrams directData pair2242 1375 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1375
      59 59 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1375
        2242 1375 0 0 59 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3978 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 25 59
        50 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3978 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_1417 :
    rowColumnCheck integerGrams directData pair2242 1417 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1417
      59 59 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1417
        2242 1417 0 0 59 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3979 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 26 59
        58 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3979 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_1458 :
    rowColumnCheck integerGrams directData pair2242 1458 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1458
      59 59 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1458
        2242 1458 0 0 59 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3980 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 27 27 59
        190 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3980 ordered_query1868
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1498 :
    rowColumnCheck integerGrams directData pair2242 1498 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1498
      59 59 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1498
        2242 1498 0 0 59 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3981 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 28 28 59
        254 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3981 ordered_query1935
        mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1537 :
    rowColumnCheck integerGrams directData pair2242 1537 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1537
      59 59 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1537
        2242 1537 0 0 59 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3982 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 29 29 59
        250 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3982 ordered_query2002
        mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1575 :
    rowColumnCheck integerGrams directData pair2242 1575 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1575
      59 59 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2242.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1575
        2242 1575 0 0 59 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3983 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 30 30 59
        184 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3983 ordered_query2069
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2242_1612 :
    rowColumnCheck integerGrams directData pair2242 1612 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1612
      59 59 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1612
        2242 1612 0 0 59 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3984 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 31 59
        176 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3984 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_1648 :
    rowColumnCheck integerGrams directData pair2242 1648 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1648
      59 59 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1648
        2242 1648 0 0 59 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 32 59
        48 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3985 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_1683 :
    rowColumnCheck integerGrams directData pair2242 1683 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1683
      59 59 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1683
        2242 1683 0 0 59 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3986 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 33 33 59
        56 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3986 ordered_query2270
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
