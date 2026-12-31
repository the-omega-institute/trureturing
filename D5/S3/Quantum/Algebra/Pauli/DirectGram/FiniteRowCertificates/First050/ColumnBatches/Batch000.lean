/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch000.coefficient_2125_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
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

theorem coefficient_2125_0738 :
    rowColumnCheck integerGrams directData pair2125 738 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0738
      50 50 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2125.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0738
        2125 738 0 0 50 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 12 12 50
        209 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3362 ordered_query0854
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2125_0793 :
    rowColumnCheck integerGrams directData pair2125 793 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0793
      50 50 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0793
        2125 793 0 0 50 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 13 13 50
        217 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3363 ordered_query0921
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_0847 :
    rowColumnCheck integerGrams directData pair2125 847 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0847
      50 50 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0847
        2125 847 0 0 50 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 14 14 50
        89 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3364 ordered_query0988
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_0900 :
    rowColumnCheck integerGrams directData pair2125 900 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0900
      50 50 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0900
        2125 900 0 0 50 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 15 50
        81 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3365 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_0952 :
    rowColumnCheck integerGrams directData pair2125 952 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair0952
      50 50 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2125.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair0952
        2125 952 0 0 50 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 16 50
        147 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3366 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2125_1003 :
    rowColumnCheck integerGrams directData pair2125 1003 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1003
      50 50 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1003
        2125 1003 0 0 50 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 17 17 50
        155 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3367 ordered_query1189
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_1053 :
    rowColumnCheck integerGrams directData pair2125 1053 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1053
      50 50 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1053
        2125 1053 0 0 50 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 18 18 50
        27 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3368 ordered_query1256
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_1102 :
    rowColumnCheck integerGrams directData pair2125 1102 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1102
      50 50 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1102
        2125 1102 0 0 50 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 19 50
        19 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3369 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_1150 :
    rowColumnCheck integerGrams directData pair2125 1150 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1150
      50 50 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1150
        2125 1150 0 0 50 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 20 20 50
        151 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3370 ordered_query1390
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1197 :
    rowColumnCheck integerGrams directData pair2125 1197 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1197
      50 50 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1197
        2125 1197 0 0 50 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 21 21 50
        215 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3371 ordered_query1457
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1243 :
    rowColumnCheck integerGrams directData pair2125 1243 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1243
      50 50 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1243
        2125 1243 0 0 50 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 22 22 50
        211 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3372 ordered_query1524
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1288 :
    rowColumnCheck integerGrams directData pair2125 1288 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1288
      50 50 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2125.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1288
        2125 1288 0 0 50 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 23 50
        179 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3373 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2125_1332 :
    rowColumnCheck integerGrams directData pair2125 1332 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1332
      50 50 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1332
        2125 1332 0 0 50 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 24 50
        187 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_1375 :
    rowColumnCheck integerGrams directData pair2125 1375 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1375
      50 50 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1375
        2125 1375 0 0 50 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 25 25 50
        59 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3375 ordered_query1725
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_1417 :
    rowColumnCheck integerGrams directData pair2125 1417 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1417
      50 50 26 26 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1417
        2125 1417 0 0 50 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 26 50
        51 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3376 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_1458 :
    rowColumnCheck integerGrams directData pair2125 1458 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1458
      50 50 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1458
        2125 1458 0 0 50 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 27 27 50
        183 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3377 ordered_query1859
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1498 :
    rowColumnCheck integerGrams directData pair2125 1498 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1498
      50 50 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1498
        2125 1498 0 0 50 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 28 28 50
        247 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3378 ordered_query1926
        mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1537 :
    rowColumnCheck integerGrams directData pair2125 1537 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1537
      50 50 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1537
        2125 1537 0 0 50 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 29 29 50
        243 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3379 ordered_query1993
        mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1575 :
    rowColumnCheck integerGrams directData pair2125 1575 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1575
      50 50 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2125.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1575
        2125 1575 0 0 50 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 30 30 50
        177 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3380 ordered_query2060
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2125_1612 :
    rowColumnCheck integerGrams directData pair2125 1612 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1612
      50 50 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1612
        2125 1612 0 0 50 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3381 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 31 31 50
        185 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3381 ordered_query2127
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_1648 :
    rowColumnCheck integerGrams directData pair2125 1648 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1648
      50 50 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1648
        2125 1648 0 0 50 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 32 32 50
        57 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3382 ordered_query2194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_1683 :
    rowColumnCheck integerGrams directData pair2125 1683 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1683
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1683
      50 50 33 33 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1683
        2125 1683 0 0 50 33 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 33 50
        49 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3383 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
