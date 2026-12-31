/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch000.coefficient_2107_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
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

theorem coefficient_2107_0000 :
    rowColumnCheck integerGrams directData pair2107 0 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0000
      49 49 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2107.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0000
        2107 0 0 0 49 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 0 49
        153 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2107_0067 :
    rowColumnCheck integerGrams directData pair2107 67 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0067
      49 49 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2107.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0067
        2107 67 0 0 49 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 1 49
        145 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2107_0133 :
    rowColumnCheck integerGrams directData pair2107 133 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0133
      49 49 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2107.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0133
        2107 133 0 0 49 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 2 49
        17 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3285 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2107_0198 :
    rowColumnCheck integerGrams directData pair2107 198 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0198
      49 49 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2107.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0198
        2107 198 0 0 49 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 3 49
        25 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2107_0262 :
    rowColumnCheck integerGrams directData pair2107 262 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0262
      49 49 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0262
        2107 262 0 0 49 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 4 49
        157 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3287 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_0325 :
    rowColumnCheck integerGrams directData pair2107 325 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0325
      49 49 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0325
        2107 325 0 0 49 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 5 49
        149 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0387 :
    rowColumnCheck integerGrams directData pair2107 387 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0387
      49 49 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0387
        2107 387 0 0 49 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 6 49
        21 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_0448 :
    rowColumnCheck integerGrams directData pair2107 448 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0448
      49 49 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0448
        2107 448 0 0 49 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 7 49
        29 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0508 :
    rowColumnCheck integerGrams directData pair2107 508 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0508
      49 49 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0508
        2107 508 0 0 49 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 8 49
        221 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3291 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_0567 :
    rowColumnCheck integerGrams directData pair2107 567 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0567
      49 49 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0567
        2107 567 0 0 49 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 9 49
        213 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3292 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0625 :
    rowColumnCheck integerGrams directData pair2107 625 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0625
      49 49 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0625
        2107 625 0 0 49 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 10 49
        85 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_0682 :
    rowColumnCheck integerGrams directData pair2107 682 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0682
      49 49 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0682
        2107 682 0 0 49 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 11 49
        93 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0738 :
    rowColumnCheck integerGrams directData pair2107 738 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0738
      49 49 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0738
        2107 738 0 0 49 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 12 49
        217 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3295 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_0793 :
    rowColumnCheck integerGrams directData pair2107 793 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0793
      49 49 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0793
        2107 793 0 0 49 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 13 49
        209 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0847 :
    rowColumnCheck integerGrams directData pair2107 847 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0847
      49 49 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0847
        2107 847 0 0 49 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 14 49
        81 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_0900 :
    rowColumnCheck integerGrams directData pair2107 900 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0900
      49 49 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0900
        2107 900 0 0 49 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 15 49
        89 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3298 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0952 :
    rowColumnCheck integerGrams directData pair2107 952 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0952
      49 49 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0952
        2107 952 0 0 49 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 16 49
        155 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3299 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_1003 :
    rowColumnCheck integerGrams directData pair2107 1003 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1003
      49 49 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1003
        2107 1003 0 0 49 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 17 49
        147 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1053 :
    rowColumnCheck integerGrams directData pair2107 1053 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1053
      49 49 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1053
        2107 1053 0 0 49 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 18 49
        19 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_1102 :
    rowColumnCheck integerGrams directData pair2107 1102 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1102
      49 49 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1102
        2107 1102 0 0 49 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 19 49
        27 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1150 :
    rowColumnCheck integerGrams directData pair2107 1150 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1150
      49 49 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1150
        2107 1150 0 0 49 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 20 20 49
        159 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3303 ordered_query1389
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1197 :
    rowColumnCheck integerGrams directData pair2107 1197 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1197
      49 49 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1197
        2107 1197 0 0 49 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 21 21 49
        223 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3304 ordered_query1456
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1243 :
    rowColumnCheck integerGrams directData pair2107 1243 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1243
      49 49 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1243
        2107 1243 0 0 49 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 22 22 49
        219 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3305 ordered_query1523
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1288 :
    rowColumnCheck integerGrams directData pair2107 1288 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1288
      49 49 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1288
        2107 1288 0 0 49 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 23 49
        187 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3306 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_1332 :
    rowColumnCheck integerGrams directData pair2107 1332 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1332
      49 49 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1332
        2107 1332 0 0 49 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 24 49
        179 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1375 :
    rowColumnCheck integerGrams directData pair2107 1375 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1375
      49 49 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1375
        2107 1375 0 0 49 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 25 49
        51 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_1417 :
    rowColumnCheck integerGrams directData pair2107 1417 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1417
      49 49 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1417
        2107 1417 0 0 49 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 26 49
        59 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1458 :
    rowColumnCheck integerGrams directData pair2107 1458 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1458
      49 49 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1458
        2107 1458 0 0 49 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 27 27 49
        191 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3310 ordered_query1858
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1498 :
    rowColumnCheck integerGrams directData pair2107 1498 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1498
      49 49 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1498
        2107 1498 0 0 49 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 28 28 49
        255 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3311 ordered_query1925
        mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1537 :
    rowColumnCheck integerGrams directData pair2107 1537 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1537
      49 49 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1537
        2107 1537 0 0 49 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 29 29 49
        251 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3312 ordered_query1992
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1575 :
    rowColumnCheck integerGrams directData pair2107 1575 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1575
      49 49 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1575
        2107 1575 0 0 49 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 30 49
        185 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3313 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_1612 :
    rowColumnCheck integerGrams directData pair2107 1612 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1612
      49 49 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1612
        2107 1612 0 0 49 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 31 49
        177 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1648 :
    rowColumnCheck integerGrams directData pair2107 1648 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1648
      49 49 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1648
        2107 1648 0 0 49 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 32 49
        49 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_1683 :
    rowColumnCheck integerGrams directData pair2107 1683 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1683
      49 49 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1683
        2107 1683 0 0 49 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 33 49
        57 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
