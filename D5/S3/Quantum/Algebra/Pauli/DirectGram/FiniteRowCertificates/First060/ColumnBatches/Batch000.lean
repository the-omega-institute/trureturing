/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First060/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First060/ColumnBatches/Batch000.coefficient_2250_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2250_0000 :
    rowColumnCheck integerGrams directData pair2250 0 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0000
      60 60 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2250.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0000
        2250 0 0 0 60 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 0 60
        144 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query4020 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2250_0067 :
    rowColumnCheck integerGrams directData pair2250 67 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0067
      60 60 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2250.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0067
        2250 67 0 0 60 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 1 60
        152 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2250_0133 :
    rowColumnCheck integerGrams directData pair2250 133 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0133
      60 60 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2250.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0133
        2250 133 0 0 60 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 2 60
        24 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2250_0198 :
    rowColumnCheck integerGrams directData pair2250 198 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0198
      60 60 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2250.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0198
        2250 198 0 0 60 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 3 60
        16 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4023 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2250_0262 :
    rowColumnCheck integerGrams directData pair2250 262 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0262
      60 60 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2250.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0262
        2250 262 0 0 60 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 4 4 60
        148 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4024 ordered_query0328
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2250_0325 :
    rowColumnCheck integerGrams directData pair2250 325 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0325
      60 60 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0325
        2250 325 0 0 60 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 5 60
        156 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4025 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_0387 :
    rowColumnCheck integerGrams directData pair2250 387 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0387
      60 60 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0387
        2250 387 0 0 60 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 6 6 60
        28 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4026 ordered_query0462
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_0448 :
    rowColumnCheck integerGrams directData pair2250 448 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0448
      60 60 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0448
        2250 448 0 0 60 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 7 60
        20 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4027 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_0508 :
    rowColumnCheck integerGrams directData pair2250 508 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0508
      60 60 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2250.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0508
        2250 508 0 0 60 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 8 8 60
        212 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4028 ordered_query0596
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2250_0567 :
    rowColumnCheck integerGrams directData pair2250 567 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0567
      60 60 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0567
        2250 567 0 0 60 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 9 60
        220 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4029 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_0625 :
    rowColumnCheck integerGrams directData pair2250 625 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0625
      60 60 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0625
        2250 625 0 0 60 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 10 10 60
        92 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4030 ordered_query0730
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_0682 :
    rowColumnCheck integerGrams directData pair2250 682 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0682
      60 60 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0682
        2250 682 0 0 60 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 11 60
        84 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4031 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_0738 :
    rowColumnCheck integerGrams directData pair2250 738 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0738
      60 60 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2250.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0738
        2250 738 0 0 60 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 12 12 60
        208 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4032 ordered_query0864
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2250_0793 :
    rowColumnCheck integerGrams directData pair2250 793 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0793
      60 60 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0793
        2250 793 0 0 60 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 13 13 60
        216 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4033 ordered_query0931
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_0847 :
    rowColumnCheck integerGrams directData pair2250 847 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0847
      60 60 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0847
        2250 847 0 0 60 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 14 14 60
        88 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4034 ordered_query0998
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_0900 :
    rowColumnCheck integerGrams directData pair2250 900 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0900
      60 60 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0900
        2250 900 0 0 60 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 15 60
        80 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4035 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_0952 :
    rowColumnCheck integerGrams directData pair2250 952 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair0952
      60 60 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2250.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair0952
        2250 952 0 0 60 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 16 60
        146 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4036 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2250_1003 :
    rowColumnCheck integerGrams directData pair2250 1003 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1003
      60 60 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1003
        2250 1003 0 0 60 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 17 60
        154 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4037 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_1053 :
    rowColumnCheck integerGrams directData pair2250 1053 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1053
      60 60 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1053
        2250 1053 0 0 60 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 18 60
        26 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4038 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_1102 :
    rowColumnCheck integerGrams directData pair2250 1102 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1102
      60 60 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1102
        2250 1102 0 0 60 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 19 60
        18 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4039 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_1150 :
    rowColumnCheck integerGrams directData pair2250 1150 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1150
      60 60 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1150
        2250 1150 0 0 60 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 20 20 60
        150 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4040 ordered_query1400
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1197 :
    rowColumnCheck integerGrams directData pair2250 1197 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1197
      60 60 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1197
        2250 1197 0 0 60 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 21 21 60
        214 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4041 ordered_query1467
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1243 :
    rowColumnCheck integerGrams directData pair2250 1243 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1243
      60 60 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1243
        2250 1243 0 0 60 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 22 22 60
        210 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4042 ordered_query1534
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1288 :
    rowColumnCheck integerGrams directData pair2250 1288 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1288
      60 60 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2250.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1288
        2250 1288 0 0 60 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 23 60
        178 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4043 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2250_1332 :
    rowColumnCheck integerGrams directData pair2250 1332 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1332
      60 60 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1332
        2250 1332 0 0 60 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 24 60
        186 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4044 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_1375 :
    rowColumnCheck integerGrams directData pair2250 1375 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1375
      60 60 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1375
        2250 1375 0 0 60 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 25 25 60
        58 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4045 ordered_query1735
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_1417 :
    rowColumnCheck integerGrams directData pair2250 1417 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1417
      60 60 26 26 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1417
        2250 1417 0 0 60 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 26 60
        50 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4046 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_1458 :
    rowColumnCheck integerGrams directData pair2250 1458 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1458
      60 60 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1458
        2250 1458 0 0 60 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 27 27 60
        182 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4047 ordered_query1869
        mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1498 :
    rowColumnCheck integerGrams directData pair2250 1498 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1498
      60 60 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1498
        2250 1498 0 0 60 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 28 28 60
        246 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4048 ordered_query1936
        mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1537 :
    rowColumnCheck integerGrams directData pair2250 1537 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1537
      60 60 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1537
        2250 1537 0 0 60 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 29 29 60
        242 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4049 ordered_query2003
        mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1575 :
    rowColumnCheck integerGrams directData pair2250 1575 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1575
      60 60 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2250.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1575
        2250 1575 0 0 60 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 30 30 60
        176 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4050 ordered_query2070
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2250_1612 :
    rowColumnCheck integerGrams directData pair2250 1612 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1612
      60 60 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1612
        2250 1612 0 0 60 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 31 31 60
        184 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4051 ordered_query2137
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_1648 :
    rowColumnCheck integerGrams directData pair2250 1648 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1648
      60 60 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1648
        2250 1648 0 0 60 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 32 32 60
        56 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4052 ordered_query2204
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_1683 :
    rowColumnCheck integerGrams directData pair2250 1683 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1683
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1683
      60 60 33 33 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1683
        2250 1683 0 0 60 33 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 33 60
        48 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4053 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
