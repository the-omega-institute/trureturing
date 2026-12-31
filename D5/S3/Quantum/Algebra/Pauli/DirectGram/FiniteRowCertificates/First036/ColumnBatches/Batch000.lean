/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First036/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First036/ColumnBatches/Batch000.coefficient_1782_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1782_0000 :
    rowColumnCheck integerGrams directData pair1782 0 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0000
      36 36 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1782.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0000
        1782 0 0 0 36 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 0 0 36
        96 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2412 ordered_query0036
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1782_0067 :
    rowColumnCheck integerGrams directData pair1782 67 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0067
      36 36 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1782.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0067
        1782 67 0 0 36 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 1 1 36
        104 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2413 ordered_query0103
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1782_0133 :
    rowColumnCheck integerGrams directData pair1782 133 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0133
      36 36 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1782.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0133
        1782 133 0 0 36 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 2 2 36
        232 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2414 ordered_query0170
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1782_0198 :
    rowColumnCheck integerGrams directData pair1782 198 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0198
      36 36 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1782.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0198
        1782 198 0 0 36 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 3 3 36
        224 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2415 ordered_query0237
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1782_0262 :
    rowColumnCheck integerGrams directData pair1782 262 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0262
      36 36 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1782.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0262
        1782 262 0 0 36 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 4 4 36
        100 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2416 ordered_query0304
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1782_0325 :
    rowColumnCheck integerGrams directData pair1782 325 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0325
      36 36 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0325
        1782 325 0 0 36 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 5 5 36
        108 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2417 ordered_query0371
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_0387 :
    rowColumnCheck integerGrams directData pair1782 387 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0387
      36 36 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0387
        1782 387 0 0 36 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 6 6 36
        236 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2418 ordered_query0438
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_0448 :
    rowColumnCheck integerGrams directData pair1782 448 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0448
      36 36 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0448
        1782 448 0 0 36 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 7 7 36
        228 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2419 ordered_query0505
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_0508 :
    rowColumnCheck integerGrams directData pair1782 508 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0508
      36 36 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1782.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0508
        1782 508 0 0 36 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 8 36
        36 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2420 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1782_0567 :
    rowColumnCheck integerGrams directData pair1782 567 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0567
      36 36 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0567
        1782 567 0 0 36 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 9 9 36
        44 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2421 ordered_query0639
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_0625 :
    rowColumnCheck integerGrams directData pair1782 625 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0625
      36 36 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0625
        1782 625 0 0 36 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 10 10 36
        172 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2422 ordered_query0706
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_0682 :
    rowColumnCheck integerGrams directData pair1782 682 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0682
      36 36 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0682
        1782 682 0 0 36 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 11 36
        164 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2423 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_0738 :
    rowColumnCheck integerGrams directData pair1782 738 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0738
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0738
      36 36 12 12 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1782.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0738
        1782 738 0 0 36 12 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 12 36
        32 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2424 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1782_0793 :
    rowColumnCheck integerGrams directData pair1782 793 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0793
      36 36 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1782.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0793
        1782 793 0 0 36 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 13 13 36
        40 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2425 ordered_query0907
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1782_0847 :
    rowColumnCheck integerGrams directData pair1782 847 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0847
      36 36 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1782.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0847
        1782 847 0 0 36 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 14 14 36
        168 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2426 ordered_query0974
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1782_0900 :
    rowColumnCheck integerGrams directData pair1782 900 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0900
      36 36 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1782.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0900
        1782 900 0 0 36 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 15 15 36
        160 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2427 ordered_query1041
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1782_0952 :
    rowColumnCheck integerGrams directData pair1782 952 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair0952
      36 36 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1782.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair0952
        1782 952 0 0 36 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 16 16 36
        98 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2428 ordered_query1108
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1782_1003 :
    rowColumnCheck integerGrams directData pair1782 1003 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1003
      36 36 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1003
        1782 1003 0 0 36 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 17 17 36
        106 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2429 ordered_query1175
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_1053 :
    rowColumnCheck integerGrams directData pair1782 1053 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1053
      36 36 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1053
        1782 1053 0 0 36 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 18 18 36
        234 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2430 ordered_query1242
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_1102 :
    rowColumnCheck integerGrams directData pair1782 1102 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1102
      36 36 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1102
        1782 1102 0 0 36 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 19 19 36
        226 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2431 ordered_query1309
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_1150 :
    rowColumnCheck integerGrams directData pair1782 1150 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1150
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1150
      36 36 20 20 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1782.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1150
        1782 1150 0 0 36 20 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 20 20 36
        102 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2432 ordered_query1376
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1782_1197 :
    rowColumnCheck integerGrams directData pair1782 1197 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1197
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1197
      36 36 21 21 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1782.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1197
        1782 1197 0 0 36 21 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 21 21 36
        38 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2433 ordered_query1443
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1782_1243 :
    rowColumnCheck integerGrams directData pair1782 1243 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1243
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1243
      36 36 22 22 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1782.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1243
        1782 1243 0 0 36 22 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 22 36
        34 1 36 26 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2434 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1782_1288 :
    rowColumnCheck integerGrams directData pair1782 1288 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1288
      36 36 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1782.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1288
        1782 1288 0 0 36 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 23 36
        66 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2435 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1782_1332 :
    rowColumnCheck integerGrams directData pair1782 1332 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1332
      36 36 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1332
        1782 1332 0 0 36 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 24 24 36
        74 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2436 ordered_query1644
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_1375 :
    rowColumnCheck integerGrams directData pair1782 1375 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1375
      36 36 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1375
        1782 1375 0 0 36 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 25 25 36
        202 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2437 ordered_query1711
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_1417 :
    rowColumnCheck integerGrams directData pair1782 1417 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1417
      36 36 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1782.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1417
        1782 1417 0 0 36 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 26 26 36
        194 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2438 ordered_query1778
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1782_1458 :
    rowColumnCheck integerGrams directData pair1782 1458 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1458
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1458
      36 36 27 27 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1782.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1458
        1782 1458 0 0 36 27 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 27 27 36
        70 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2439 ordered_query1845
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1782_1498 :
    rowColumnCheck integerGrams directData pair1782 1498 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1498
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1498
      36 36 28 28 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1782.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1498
        1782 1498 0 0 36 28 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 28 36
        6 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2440 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1782_1537 :
    rowColumnCheck integerGrams directData pair1782 1537 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1537
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1537
      36 36 29 29 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1782.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1537
        1782 1537 0 0 36 29 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 29 36
        2 1 36 26 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2441 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1782_1575 :
    rowColumnCheck integerGrams directData pair1782 1575 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1575
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1575
      36 36 30 30 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1782.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1575
        1782 1575 0 0 36 30 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 30 36
        64 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2442 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1782_1612 :
    rowColumnCheck integerGrams directData pair1782 1612 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1612
      36 36 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1782.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1612
        1782 1612 0 0 36 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 31 31 36
        72 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2443 ordered_query2113
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1782_1648 :
    rowColumnCheck integerGrams directData pair1782 1648 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1648
      36 36 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1782.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1648
        1782 1648 0 0 36 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 32 32 36
        200 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2444 ordered_query2180
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1782_1683 :
    rowColumnCheck integerGrams directData pair1782 1683 = true := by
  apply row_decoded_column integerGrams directData pair1782 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1782 pair1683
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1782 pair1683
      36 36 33 33 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1782.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1782 pair1683
        1782 1683 0 0 36 33 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1782 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 33 36
        192 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2445 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
