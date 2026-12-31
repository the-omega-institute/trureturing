/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First061/ColumnBatches/Batch000.coefficient_2257_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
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

theorem coefficient_2257_0000 :
    rowColumnCheck integerGrams directData pair2257 0 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0000
      61 61 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2257.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0000
        2257 0 0 0 61 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 0 61
        20 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query4087 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2257_0067 :
    rowColumnCheck integerGrams directData pair2257 67 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0067
      61 61 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2257.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0067
        2257 67 0 0 61 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 1 1 61
        28 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4088 ordered_query0128
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2257_0133 :
    rowColumnCheck integerGrams directData pair2257 133 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0133
      61 61 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2257.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0133
        2257 133 0 0 61 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 2 61
        156 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4089 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2257_0198 :
    rowColumnCheck integerGrams directData pair2257 198 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0198
      61 61 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2257.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0198
        2257 198 0 0 61 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 3 3 61
        148 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4090 ordered_query0262
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2257_0262 :
    rowColumnCheck integerGrams directData pair2257 262 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0262
      61 61 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2257.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0262
        2257 262 0 0 61 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 4 61
        16 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4091 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2257_0325 :
    rowColumnCheck integerGrams directData pair2257 325 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0325
      61 61 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0325
        2257 325 0 0 61 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 5 61
        24 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4092 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_0387 :
    rowColumnCheck integerGrams directData pair2257 387 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0387
      61 61 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0387
        2257 387 0 0 61 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 6 61
        152 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4093 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_0448 :
    rowColumnCheck integerGrams directData pair2257 448 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0448
      61 61 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0448
        2257 448 0 0 61 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 7 61
        144 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4094 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_0508 :
    rowColumnCheck integerGrams directData pair2257 508 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0508
      61 61 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2257.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0508
        2257 508 0 0 61 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 8 61
        80 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4095 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2257_0567 :
    rowColumnCheck integerGrams directData pair2257 567 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0567
      61 61 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0567
        2257 567 0 0 61 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 9 9 61
        88 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4096 ordered_query0664
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_0625 :
    rowColumnCheck integerGrams directData pair2257 625 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0625
      61 61 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0625
        2257 625 0 0 61 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 10 61
        216 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4097 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_0682 :
    rowColumnCheck integerGrams directData pair2257 682 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0682
      61 61 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0682
        2257 682 0 0 61 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 11 11 61
        208 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4098 ordered_query0798
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_0738 :
    rowColumnCheck integerGrams directData pair2257 738 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0738
      61 61 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2257.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0738
        2257 738 0 0 61 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 12 61
        84 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4099 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2257_0793 :
    rowColumnCheck integerGrams directData pair2257 793 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0793
      61 61 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0793
        2257 793 0 0 61 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 13 13 61
        92 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4100 ordered_query0932
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_0847 :
    rowColumnCheck integerGrams directData pair2257 847 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0847
      61 61 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0847
        2257 847 0 0 61 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 14 61
        220 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4101 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_0900 :
    rowColumnCheck integerGrams directData pair2257 900 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0900
      61 61 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0900
        2257 900 0 0 61 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 15 15 61
        212 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4102 ordered_query1066
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_0952 :
    rowColumnCheck integerGrams directData pair2257 952 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair0952
      61 61 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2257.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair0952
        2257 952 0 0 61 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 16 61
        22 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4103 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2257_1003 :
    rowColumnCheck integerGrams directData pair2257 1003 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1003
      61 61 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1003
        2257 1003 0 0 61 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 17 17 61
        30 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4104 ordered_query1200
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2257_1053 :
    rowColumnCheck integerGrams directData pair2257 1053 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1053
      61 61 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1053
        2257 1053 0 0 61 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 18 18 61
        158 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4105 ordered_query1267
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2257_1102 :
    rowColumnCheck integerGrams directData pair2257 1102 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1102
      61 61 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1102
        2257 1102 0 0 61 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 19 19 61
        150 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4106 ordered_query1334
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2257_1150 :
    rowColumnCheck integerGrams directData pair2257 1150 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1150
      61 61 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1150
        2257 1150 0 0 61 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 20 61
        18 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4107 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_1197 :
    rowColumnCheck integerGrams directData pair2257 1197 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1197
      61 61 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1197
        2257 1197 0 0 61 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 21 61
        82 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4108 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1243 :
    rowColumnCheck integerGrams directData pair2257 1243 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1243
      61 61 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1243
        2257 1243 0 0 61 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 22 61
        86 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4109 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1288 :
    rowColumnCheck integerGrams directData pair2257 1288 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1288
      61 61 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2257.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1288
        2257 1288 0 0 61 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 23 61
        54 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4110 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2257_1332 :
    rowColumnCheck integerGrams directData pair2257 1332 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1332
      61 61 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1332
        2257 1332 0 0 61 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 24 24 61
        62 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4111 ordered_query1669
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2257_1375 :
    rowColumnCheck integerGrams directData pair2257 1375 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1375
      61 61 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1375
        2257 1375 0 0 61 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 25 25 61
        190 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4112 ordered_query1736
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2257_1417 :
    rowColumnCheck integerGrams directData pair2257 1417 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1417
      61 61 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1417
        2257 1417 0 0 61 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 26 26 61
        182 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4113 ordered_query1803
        mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2257_1458 :
    rowColumnCheck integerGrams directData pair2257 1458 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1458
      61 61 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2257.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1458
        2257 1458 0 0 61 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 27 61
        50 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4114 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2257_1498 :
    rowColumnCheck integerGrams directData pair2257 1498 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1498
      61 61 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1498
        2257 1498 0 0 61 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 28 61
        114 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4115 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1537 :
    rowColumnCheck integerGrams directData pair2257 1537 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1537
      61 61 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2257.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1537
        2257 1537 0 0 61 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 29 61
        118 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2257_1575 :
    rowColumnCheck integerGrams directData pair2257 1575 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1575
      61 61 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2257.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1575
        2257 1575 0 0 61 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 30 30 61
        52 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4117 ordered_query2071
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2257_1612 :
    rowColumnCheck integerGrams directData pair2257 1612 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1612
      61 61 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1612
        2257 1612 0 0 61 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 31 31 61
        60 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4118 ordered_query2138
        First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2257_1648 :
    rowColumnCheck integerGrams directData pair2257 1648 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1648
      61 61 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1648
        2257 1648 0 0 61 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 32 32 61
        188 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4119 ordered_query2205
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2257_1683 :
    rowColumnCheck integerGrams directData pair2257 1683 = true := by
  apply row_decoded_column integerGrams directData pair2257 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2257 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2257 pair1683
      61 61 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2257.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2257 pair1683
        2257 1683 0 0 61 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2257 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 33 33 61
        180 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4120 ordered_query2272
        First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
