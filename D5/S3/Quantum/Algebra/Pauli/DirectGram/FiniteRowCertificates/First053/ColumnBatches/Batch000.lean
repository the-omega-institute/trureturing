/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch000.coefficient_2173_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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

theorem coefficient_2173_0000 :
    rowColumnCheck integerGrams directData pair2173 0 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0000
      53 53 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2173.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0000
        2173 0 0 0 53 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 0 53
        81 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3551 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2173_0067 :
    rowColumnCheck integerGrams directData pair2173 67 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0067
      53 53 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0067
        2173 67 0 0 53 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 1 1 53
        89 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3552 ordered_query0120
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_0133 :
    rowColumnCheck integerGrams directData pair2173 133 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0133
      53 53 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0133
        2173 133 0 0 53 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 2 2 53
        217 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3553 ordered_query0187
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_0198 :
    rowColumnCheck integerGrams directData pair2173 198 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0198
      53 53 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0198
        2173 198 0 0 53 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 3 3 53
        209 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3554 ordered_query0254
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_0262 :
    rowColumnCheck integerGrams directData pair2173 262 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0262
      53 53 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2173.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0262
        2173 262 0 0 53 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 4 53
        85 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3555 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2173_0325 :
    rowColumnCheck integerGrams directData pair2173 325 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0325
      53 53 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0325
        2173 325 0 0 53 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 5 5 53
        93 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3556 ordered_query0388
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0387 :
    rowColumnCheck integerGrams directData pair2173 387 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0387
      53 53 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0387
        2173 387 0 0 53 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 6 6 53
        221 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3557 ordered_query0455
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0448 :
    rowColumnCheck integerGrams directData pair2173 448 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0448
      53 53 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0448
        2173 448 0 0 53 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 7 7 53
        213 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3558 ordered_query0522
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0508 :
    rowColumnCheck integerGrams directData pair2173 508 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0508
      53 53 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2173.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0508
        2173 508 0 0 53 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 8 53
        21 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2173_0567 :
    rowColumnCheck integerGrams directData pair2173 567 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0567
      53 53 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0567
        2173 567 0 0 53 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 9 53
        29 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3560 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0625 :
    rowColumnCheck integerGrams directData pair2173 625 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0625
      53 53 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0625
        2173 625 0 0 53 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 10 53
        157 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3561 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0682 :
    rowColumnCheck integerGrams directData pair2173 682 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0682
      53 53 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0682
        2173 682 0 0 53 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 11 53
        149 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3562 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0738 :
    rowColumnCheck integerGrams directData pair2173 738 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0738
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0738
      53 53 12 12 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2173.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0738
        2173 738 0 0 53 12 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 12 53
        17 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3563 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2173_0793 :
    rowColumnCheck integerGrams directData pair2173 793 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0793
      53 53 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2173.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0793
        2173 793 0 0 53 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 13 53
        25 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3564 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2173_0847 :
    rowColumnCheck integerGrams directData pair2173 847 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0847
      53 53 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2173.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0847
        2173 847 0 0 53 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 14 53
        153 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3565 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2173_0900 :
    rowColumnCheck integerGrams directData pair2173 900 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0900
      53 53 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2173.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0900
        2173 900 0 0 53 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 15 53
        145 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3566 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2173_0952 :
    rowColumnCheck integerGrams directData pair2173 952 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0952
      53 53 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0952
        2173 952 0 0 53 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 16 16 53
        83 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3567 ordered_query1125
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_1003 :
    rowColumnCheck integerGrams directData pair2173 1003 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1003
      53 53 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1003
        2173 1003 0 0 53 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 17 17 53
        91 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3568 ordered_query1192
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2173_1053 :
    rowColumnCheck integerGrams directData pair2173 1053 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1053
      53 53 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1053
        2173 1053 0 0 53 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 18 18 53
        219 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3569 ordered_query1259
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2173_1102 :
    rowColumnCheck integerGrams directData pair2173 1102 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1102
      53 53 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1102
        2173 1102 0 0 53 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 19 19 53
        211 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3570 ordered_query1326
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2173_1150 :
    rowColumnCheck integerGrams directData pair2173 1150 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1150
      53 53 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1150
        2173 1150 0 0 53 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 20 20 53
        87 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3571 ordered_query1393
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_1197 :
    rowColumnCheck integerGrams directData pair2173 1197 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1197
      53 53 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1197
        2173 1197 0 0 53 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 21 21 53
        23 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3572 ordered_query1460
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_1243 :
    rowColumnCheck integerGrams directData pair2173 1243 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1243
      53 53 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2173.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1243
        2173 1243 0 0 53 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 22 53
        19 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3573 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2173_1288 :
    rowColumnCheck integerGrams directData pair2173 1288 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1288
      53 53 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1288
        2173 1288 0 0 53 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 23 23 53
        115 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3574 ordered_query1594
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_1332 :
    rowColumnCheck integerGrams directData pair2173 1332 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1332
      53 53 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1332
        2173 1332 0 0 53 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 24 24 53
        123 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3575 ordered_query1661
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2173_1375 :
    rowColumnCheck integerGrams directData pair2173 1375 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1375
      53 53 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1375
        2173 1375 0 0 53 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 25 25 53
        251 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3576 ordered_query1728
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2173_1417 :
    rowColumnCheck integerGrams directData pair2173 1417 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1417
      53 53 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1417
        2173 1417 0 0 53 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 26 26 53
        243 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3577 ordered_query1795
        mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2173_1458 :
    rowColumnCheck integerGrams directData pair2173 1458 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1458
      53 53 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1458
        2173 1458 0 0 53 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 27 27 53
        119 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3578 ordered_query1862
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_1498 :
    rowColumnCheck integerGrams directData pair2173 1498 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1498
      53 53 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1498
        2173 1498 0 0 53 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 28 28 53
        55 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3579 ordered_query1929
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_1537 :
    rowColumnCheck integerGrams directData pair2173 1537 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1537
      53 53 29 29 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2173.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1537
        2173 1537 0 0 53 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 29 53
        51 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3580 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2173_1575 :
    rowColumnCheck integerGrams directData pair2173 1575 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1575
      53 53 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1575
        2173 1575 0 0 53 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 30 30 53
        113 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3581 ordered_query2063
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_1612 :
    rowColumnCheck integerGrams directData pair2173 1612 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1612
      53 53 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1612
        2173 1612 0 0 53 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 31 31 53
        121 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3582 ordered_query2130
        mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2173_1648 :
    rowColumnCheck integerGrams directData pair2173 1648 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1648
      53 53 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1648
        2173 1648 0 0 53 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 32 32 53
        249 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3583 ordered_query2197
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2173_1683 :
    rowColumnCheck integerGrams directData pair2173 1683 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair1683
      53 53 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2173.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair1683
        2173 1683 0 0 53 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 33 33 53
        241 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3584 ordered_query2264
        mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
