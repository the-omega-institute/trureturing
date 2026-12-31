/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch000.coefficient_2142_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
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

theorem coefficient_2142_0738 :
    rowColumnCheck integerGrams directData pair2142 738 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0738
      51 51 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2142.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0738
        2142 738 0 0 51 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 12 12 51
        85 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3429 ordered_query0855
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2142_0793 :
    rowColumnCheck integerGrams directData pair2142 793 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0793
      51 51 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0793
        2142 793 0 0 51 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 13 13 51
        93 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3430 ordered_query0922
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_0847 :
    rowColumnCheck integerGrams directData pair2142 847 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0847
      51 51 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0847
        2142 847 0 0 51 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 14 14 51
        221 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3431 ordered_query0989
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_0900 :
    rowColumnCheck integerGrams directData pair2142 900 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0900
      51 51 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0900
        2142 900 0 0 51 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 15 15 51
        213 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3432 ordered_query1056
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_0952 :
    rowColumnCheck integerGrams directData pair2142 952 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair0952
      51 51 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2142.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair0952
        2142 952 0 0 51 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 16 16 51
        23 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3433 ordered_query1123
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2142_1003 :
    rowColumnCheck integerGrams directData pair2142 1003 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1003
      51 51 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1003
        2142 1003 0 0 51 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 17 17 51
        31 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3434 ordered_query1190
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2142_1053 :
    rowColumnCheck integerGrams directData pair2142 1053 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1053
      51 51 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1053
        2142 1053 0 0 51 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 18 18 51
        159 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3435 ordered_query1257
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2142_1102 :
    rowColumnCheck integerGrams directData pair2142 1102 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1102
      51 51 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1102
        2142 1102 0 0 51 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 19 19 51
        151 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3436 ordered_query1324
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2142_1150 :
    rowColumnCheck integerGrams directData pair2142 1150 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1150
      51 51 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2142.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1150
        2142 1150 0 0 51 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 20 51
        19 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3437 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2142_1197 :
    rowColumnCheck integerGrams directData pair2142 1197 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1197
      51 51 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1197
        2142 1197 0 0 51 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 21 21 51
        83 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3438 ordered_query1458
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_1243 :
    rowColumnCheck integerGrams directData pair2142 1243 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1243
      51 51 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1243
        2142 1243 0 0 51 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 22 22 51
        87 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3439 ordered_query1525
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_1288 :
    rowColumnCheck integerGrams directData pair2142 1288 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1288
      51 51 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2142.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1288
        2142 1288 0 0 51 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 23 51
        55 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3440 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2142_1332 :
    rowColumnCheck integerGrams directData pair2142 1332 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1332
      51 51 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1332
        2142 1332 0 0 51 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 24 24 51
        63 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3441 ordered_query1659
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2142_1375 :
    rowColumnCheck integerGrams directData pair2142 1375 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1375
      51 51 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1375
        2142 1375 0 0 51 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 25 25 51
        191 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3442 ordered_query1726
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2142_1417 :
    rowColumnCheck integerGrams directData pair2142 1417 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1417
      51 51 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1417
        2142 1417 0 0 51 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 26 26 51
        183 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3443 ordered_query1793
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2142_1458 :
    rowColumnCheck integerGrams directData pair2142 1458 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1458
      51 51 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2142.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1458
        2142 1458 0 0 51 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 27 51
        51 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3444 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2142_1498 :
    rowColumnCheck integerGrams directData pair2142 1498 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1498
      51 51 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1498
        2142 1498 0 0 51 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 28 51
        115 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3445 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_1537 :
    rowColumnCheck integerGrams directData pair2142 1537 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1537
      51 51 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2142.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1537
        2142 1537 0 0 51 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 29 51
        119 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3446 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2142_1575 :
    rowColumnCheck integerGrams directData pair2142 1575 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1575
      51 51 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2142.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1575
        2142 1575 0 0 51 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 30 30 51
        53 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3447 ordered_query2061
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2142_1612 :
    rowColumnCheck integerGrams directData pair2142 1612 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1612
      51 51 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1612
        2142 1612 0 0 51 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 31 31 51
        61 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3448 ordered_query2128
        mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2142_1648 :
    rowColumnCheck integerGrams directData pair2142 1648 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1648
      51 51 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1648
        2142 1648 0 0 51 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 32 32 51
        189 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3449 ordered_query2195
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2142_1683 :
    rowColumnCheck integerGrams directData pair2142 1683 = true := by
  apply row_decoded_column integerGrams directData pair2142 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2142 pair1683
      51 51 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2142.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2142 pair1683
        2142 1683 0 0 51 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2142 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3450 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 33 33 51
        181 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3450 ordered_query2262
        mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
