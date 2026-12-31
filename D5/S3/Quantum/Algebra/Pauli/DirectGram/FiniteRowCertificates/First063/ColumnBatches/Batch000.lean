/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First063/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First063/ColumnBatches/Batch000.coefficient_2268_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2268_0000 :
    rowColumnCheck integerGrams directData pair2268 0 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0000
      63 63 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2268.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0000
        2268 0 0 0 63 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 0 63
        80 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query4221 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2268_0067 :
    rowColumnCheck integerGrams directData pair2268 67 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0067
      63 63 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2268.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0067
        2268 67 0 0 63 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 1 1 63
        88 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4222 ordered_query0130
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2268_0133 :
    rowColumnCheck integerGrams directData pair2268 133 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0133
      63 63 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2268.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0133
        2268 133 0 0 63 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 2 63
        216 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4223 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2268_0198 :
    rowColumnCheck integerGrams directData pair2268 198 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0198
      63 63 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2268.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0198
        2268 198 0 0 63 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 3 3 63
        208 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4224 ordered_query0264
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2268_0262 :
    rowColumnCheck integerGrams directData pair2268 262 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0262
      63 63 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2268.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0262
        2268 262 0 0 63 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 4 63
        84 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4225 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2268_0325 :
    rowColumnCheck integerGrams directData pair2268 325 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0325
      63 63 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0325
        2268 325 0 0 63 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 5 5 63
        92 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4226 ordered_query0398
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_0387 :
    rowColumnCheck integerGrams directData pair2268 387 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0387
      63 63 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0387
        2268 387 0 0 63 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 6 63
        220 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_0448 :
    rowColumnCheck integerGrams directData pair2268 448 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0448
      63 63 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0448
        2268 448 0 0 63 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 7 63
        212 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4228 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_0508 :
    rowColumnCheck integerGrams directData pair2268 508 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0508
      63 63 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2268.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0508
        2268 508 0 0 63 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 8 63
        20 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2268_0567 :
    rowColumnCheck integerGrams directData pair2268 567 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0567
      63 63 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0567
        2268 567 0 0 63 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 9 9 63
        28 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4230 ordered_query0666
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_0625 :
    rowColumnCheck integerGrams directData pair2268 625 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0625
      63 63 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0625
        2268 625 0 0 63 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 10 63
        156 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4231 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_0682 :
    rowColumnCheck integerGrams directData pair2268 682 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0682
      63 63 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0682
        2268 682 0 0 63 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 11 11 63
        148 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4232 ordered_query0800
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_0738 :
    rowColumnCheck integerGrams directData pair2268 738 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0738
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0738
      63 63 12 12 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2268.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0738
        2268 738 0 0 63 12 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 12 63
        16 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4233 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2268_0793 :
    rowColumnCheck integerGrams directData pair2268 793 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0793
      63 63 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0793
        2268 793 0 0 63 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 13 63
        24 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4234 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_0847 :
    rowColumnCheck integerGrams directData pair2268 847 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0847
      63 63 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0847
        2268 847 0 0 63 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 14 63
        152 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4235 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_0900 :
    rowColumnCheck integerGrams directData pair2268 900 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0900
      63 63 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0900
        2268 900 0 0 63 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 15 63
        144 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4236 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_0952 :
    rowColumnCheck integerGrams directData pair2268 952 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair0952
      63 63 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2268.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair0952
        2268 952 0 0 63 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 16 16 63
        82 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4237 ordered_query1135
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2268_1003 :
    rowColumnCheck integerGrams directData pair2268 1003 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1003
      63 63 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1003
        2268 1003 0 0 63 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 17 17 63
        90 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4238 ordered_query1202
        mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2268_1053 :
    rowColumnCheck integerGrams directData pair2268 1053 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1053
      63 63 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1053
        2268 1053 0 0 63 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 18 18 63
        218 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4239 ordered_query1269
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2268_1102 :
    rowColumnCheck integerGrams directData pair2268 1102 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1102
      63 63 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1102
        2268 1102 0 0 63 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 19 19 63
        210 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4240 ordered_query1336
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2268_1150 :
    rowColumnCheck integerGrams directData pair2268 1150 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1150
      63 63 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1150
        2268 1150 0 0 63 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 20 20 63
        86 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4241 ordered_query1403
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1197 :
    rowColumnCheck integerGrams directData pair2268 1197 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1197
      63 63 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1197
        2268 1197 0 0 63 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 21 21 63
        22 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4242 ordered_query1470
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1243 :
    rowColumnCheck integerGrams directData pair2268 1243 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1243
      63 63 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1243
        2268 1243 0 0 63 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 22 63
        18 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4243 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_1288 :
    rowColumnCheck integerGrams directData pair2268 1288 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1288
      63 63 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2268.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1288
        2268 1288 0 0 63 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 23 23 63
        114 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4244 ordered_query1604
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2268_1332 :
    rowColumnCheck integerGrams directData pair2268 1332 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1332
      63 63 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1332
        2268 1332 0 0 63 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 24 24 63
        122 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4245 ordered_query1671
        mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2268_1375 :
    rowColumnCheck integerGrams directData pair2268 1375 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1375
      63 63 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1375
        2268 1375 0 0 63 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 25 25 63
        250 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4246 ordered_query1738
        mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2268_1417 :
    rowColumnCheck integerGrams directData pair2268 1417 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1417
      63 63 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1417
        2268 1417 0 0 63 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 26 26 63
        242 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4247 ordered_query1805
        mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2268_1458 :
    rowColumnCheck integerGrams directData pair2268 1458 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1458
      63 63 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1458
        2268 1458 0 0 63 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 27 27 63
        118 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4248 ordered_query1872
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1498 :
    rowColumnCheck integerGrams directData pair2268 1498 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1498
      63 63 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2268.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1498
        2268 1498 0 0 63 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 28 28 63
        54 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4249 ordered_query1939
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2268_1537 :
    rowColumnCheck integerGrams directData pair2268 1537 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1537
      63 63 29 29 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2268.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1537
        2268 1537 0 0 63 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 29 63
        50 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4250 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2268_1575 :
    rowColumnCheck integerGrams directData pair2268 1575 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1575
      63 63 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2268.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1575
        2268 1575 0 0 63 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 30 30 63
        112 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4251 ordered_query2073
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2268_1612 :
    rowColumnCheck integerGrams directData pair2268 1612 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1612
      63 63 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1612
        2268 1612 0 0 63 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 31 31 63
        120 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4252 ordered_query2140
        First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2268_1648 :
    rowColumnCheck integerGrams directData pair2268 1648 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1648
      63 63 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1648
        2268 1648 0 0 63 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 32 32 63
        248 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4253 ordered_query2207
        First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2268_1683 :
    rowColumnCheck integerGrams directData pair2268 1683 = true := by
  apply row_decoded_column integerGrams directData pair2268 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2268 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2268 pair1683
      63 63 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2268.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2268 pair1683
        2268 1683 0 0 63 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2268 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 33 33 63
        240 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4254 ordered_query2274
        First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
