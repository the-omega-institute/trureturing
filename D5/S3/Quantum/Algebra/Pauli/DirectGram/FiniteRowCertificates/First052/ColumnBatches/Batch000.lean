/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch000.coefficient_2158_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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

theorem coefficient_2158_0000 :
    rowColumnCheck integerGrams directData pair2158 0 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0000
      52 52 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2158.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0000
        2158 0 0 0 52 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 0 52
        85 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3484 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2158_0067 :
    rowColumnCheck integerGrams directData pair2158 67 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0067
      52 52 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0067
        2158 67 0 0 52 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 1 1 52
        93 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3485 ordered_query0119
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_0133 :
    rowColumnCheck integerGrams directData pair2158 133 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0133
      52 52 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0133
        2158 133 0 0 52 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 2 52
        221 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3486 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_0198 :
    rowColumnCheck integerGrams directData pair2158 198 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0198
      52 52 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0198
        2158 198 0 0 52 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 3 3 52
        213 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3487 ordered_query0253
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_0262 :
    rowColumnCheck integerGrams directData pair2158 262 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0262
      52 52 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2158.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0262
        2158 262 0 0 52 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 4 52
        81 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3488 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2158_0325 :
    rowColumnCheck integerGrams directData pair2158 325 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0325
      52 52 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0325
        2158 325 0 0 52 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 5 5 52
        89 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3489 ordered_query0387
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0387 :
    rowColumnCheck integerGrams directData pair2158 387 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0387
      52 52 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0387
        2158 387 0 0 52 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 6 52
        217 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3490 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0448 :
    rowColumnCheck integerGrams directData pair2158 448 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0448
      52 52 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0448
        2158 448 0 0 52 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 7 7 52
        209 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3491 ordered_query0521
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0508 :
    rowColumnCheck integerGrams directData pair2158 508 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0508
      52 52 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2158.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0508
        2158 508 0 0 52 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 8 52
        17 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3492 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2158_0567 :
    rowColumnCheck integerGrams directData pair2158 567 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0567
      52 52 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0567
        2158 567 0 0 52 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 9 52
        25 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3493 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_0625 :
    rowColumnCheck integerGrams directData pair2158 625 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0625
      52 52 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0625
        2158 625 0 0 52 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 10 52
        153 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3494 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_0682 :
    rowColumnCheck integerGrams directData pair2158 682 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0682
      52 52 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0682
        2158 682 0 0 52 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 11 52
        145 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3495 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_0738 :
    rowColumnCheck integerGrams directData pair2158 738 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0738
      52 52 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2158.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0738
        2158 738 0 0 52 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 12 52
        21 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2158_0793 :
    rowColumnCheck integerGrams directData pair2158 793 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0793
      52 52 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0793
        2158 793 0 0 52 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 13 13 52
        29 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3497 ordered_query0923
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0847 :
    rowColumnCheck integerGrams directData pair2158 847 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0847
      52 52 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0847
        2158 847 0 0 52 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 14 52
        157 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0900 :
    rowColumnCheck integerGrams directData pair2158 900 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0900
      52 52 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0900
        2158 900 0 0 52 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 15 52
        149 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3499 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0952 :
    rowColumnCheck integerGrams directData pair2158 952 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0952
      52 52 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0952
        2158 952 0 0 52 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 16 16 52
        87 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3500 ordered_query1124
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_1003 :
    rowColumnCheck integerGrams directData pair2158 1003 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1003
      52 52 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1003
        2158 1003 0 0 52 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 17 17 52
        95 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3501 ordered_query1191
        mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2158_1053 :
    rowColumnCheck integerGrams directData pair2158 1053 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1053
      52 52 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1053
        2158 1053 0 0 52 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 18 18 52
        223 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3502 ordered_query1258
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2158_1102 :
    rowColumnCheck integerGrams directData pair2158 1102 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1102
      52 52 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1102
        2158 1102 0 0 52 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 19 19 52
        215 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3503 ordered_query1325
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2158_1150 :
    rowColumnCheck integerGrams directData pair2158 1150 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1150
      52 52 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1150
        2158 1150 0 0 52 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 20 20 52
        83 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3504 ordered_query1392
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1197 :
    rowColumnCheck integerGrams directData pair2158 1197 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1197
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1197
      52 52 21 21 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1197
        2158 1197 0 0 52 21 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 21 52
        19 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3505 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_1243 :
    rowColumnCheck integerGrams directData pair2158 1243 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1243
      52 52 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1243
        2158 1243 0 0 52 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 22 22 52
        23 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3506 ordered_query1526
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1288 :
    rowColumnCheck integerGrams directData pair2158 1288 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1288
      52 52 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1288
        2158 1288 0 0 52 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 23 52
        119 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3507 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_1332 :
    rowColumnCheck integerGrams directData pair2158 1332 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1332
      52 52 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1332
        2158 1332 0 0 52 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 24 24 52
        127 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3508 ordered_query1660
        mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2158_1375 :
    rowColumnCheck integerGrams directData pair2158 1375 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1375
      52 52 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1375
        2158 1375 0 0 52 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 25 25 52
        255 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3509 ordered_query1727
        mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2158_1417 :
    rowColumnCheck integerGrams directData pair2158 1417 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1417
      52 52 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1417
        2158 1417 0 0 52 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 26 26 52
        247 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3510 ordered_query1794
        mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2158_1458 :
    rowColumnCheck integerGrams directData pair2158 1458 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1458
      52 52 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1458
        2158 1458 0 0 52 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 27 27 52
        115 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3511 ordered_query1861
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1498 :
    rowColumnCheck integerGrams directData pair2158 1498 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1498
      52 52 28 28 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1498
        2158 1498 0 0 52 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 28 52
        51 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3512 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_1537 :
    rowColumnCheck integerGrams directData pair2158 1537 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1537
      52 52 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1537
        2158 1537 0 0 52 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3513 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 29 52
        55 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_1575 :
    rowColumnCheck integerGrams directData pair2158 1575 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1575
      52 52 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1575
        2158 1575 0 0 52 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 30 30 52
        117 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3514 ordered_query2062
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_1612 :
    rowColumnCheck integerGrams directData pair2158 1612 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1612
      52 52 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1612
        2158 1612 0 0 52 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 31 31 52
        125 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3515 ordered_query2129
        mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2158_1648 :
    rowColumnCheck integerGrams directData pair2158 1648 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1648
      52 52 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1648
        2158 1648 0 0 52 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 32 32 52
        253 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3516 ordered_query2196
        mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2158_1683 :
    rowColumnCheck integerGrams directData pair2158 1683 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair1683
      52 52 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2158.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair1683
        2158 1683 0 0 52 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 33 33 52
        245 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3517 ordered_query2263
        mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
