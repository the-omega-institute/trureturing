/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/ColumnBatches/Batch000.coefficient_1750_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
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

theorem coefficient_1750_0000 :
    rowColumnCheck integerGrams directData pair1750 0 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0000
      35 35 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1750.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0000
        1750 0 0 0 35 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 0 0 35
        100 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2345 ordered_query0035
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1750_0067 :
    rowColumnCheck integerGrams directData pair1750 67 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0067
      35 35 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1750.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0067
        1750 67 0 0 35 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 1 1 35
        108 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2346 ordered_query0102
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1750_0133 :
    rowColumnCheck integerGrams directData pair1750 133 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0133
      35 35 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1750.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0133
        1750 133 0 0 35 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 2 2 35
        236 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2347 ordered_query0169
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1750_0198 :
    rowColumnCheck integerGrams directData pair1750 198 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0198
      35 35 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1750.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0198
        1750 198 0 0 35 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 3 3 35
        228 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2348 ordered_query0236
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1750_0262 :
    rowColumnCheck integerGrams directData pair1750 262 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0262
      35 35 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1750.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0262
        1750 262 0 0 35 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 4 4 35
        96 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2349 ordered_query0303
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1750_0325 :
    rowColumnCheck integerGrams directData pair1750 325 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0325
      35 35 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0325
        1750 325 0 0 35 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 5 5 35
        104 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2350 ordered_query0370
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_0387 :
    rowColumnCheck integerGrams directData pair1750 387 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0387
      35 35 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0387
        1750 387 0 0 35 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 6 6 35
        232 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2351 ordered_query0437
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_0448 :
    rowColumnCheck integerGrams directData pair1750 448 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0448
      35 35 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0448
        1750 448 0 0 35 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 7 7 35
        224 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2352 ordered_query0504
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_0508 :
    rowColumnCheck integerGrams directData pair1750 508 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0508
      35 35 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1750.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0508
        1750 508 0 0 35 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 8 35
        32 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2353 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1750_0567 :
    rowColumnCheck integerGrams directData pair1750 567 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0567
      35 35 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1750.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0567
        1750 567 0 0 35 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 9 9 35
        40 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2354 ordered_query0638
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1750_0625 :
    rowColumnCheck integerGrams directData pair1750 625 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0625
      35 35 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1750.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0625
        1750 625 0 0 35 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 10 10 35
        168 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2355 ordered_query0705
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1750_0682 :
    rowColumnCheck integerGrams directData pair1750 682 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0682
      35 35 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1750.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0682
        1750 682 0 0 35 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 11 11 35
        160 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2356 ordered_query0772
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1750_0738 :
    rowColumnCheck integerGrams directData pair1750 738 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0738
      35 35 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1750.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0738
        1750 738 0 0 35 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 12 35
        36 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1750_0793 :
    rowColumnCheck integerGrams directData pair1750 793 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0793
      35 35 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0793
        1750 793 0 0 35 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 13 13 35
        44 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2358 ordered_query0906
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_0847 :
    rowColumnCheck integerGrams directData pair1750 847 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0847
      35 35 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0847
        1750 847 0 0 35 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 14 14 35
        172 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2359 ordered_query0973
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_0900 :
    rowColumnCheck integerGrams directData pair1750 900 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0900
      35 35 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0900
        1750 900 0 0 35 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 15 15 35
        164 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2360 ordered_query1040
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_0952 :
    rowColumnCheck integerGrams directData pair1750 952 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair0952
      35 35 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1750.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair0952
        1750 952 0 0 35 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 16 16 35
        102 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2361 ordered_query1107
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1750_1003 :
    rowColumnCheck integerGrams directData pair1750 1003 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1003
      35 35 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1003
        1750 1003 0 0 35 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 17 17 35
        110 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2362 ordered_query1174
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_1053 :
    rowColumnCheck integerGrams directData pair1750 1053 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1053
      35 35 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1053
        1750 1053 0 0 35 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 18 18 35
        238 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2363 ordered_query1241
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_1102 :
    rowColumnCheck integerGrams directData pair1750 1102 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1102
      35 35 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1102
        1750 1102 0 0 35 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 19 19 35
        230 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2364 ordered_query1308
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_1150 :
    rowColumnCheck integerGrams directData pair1750 1150 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1150
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1150
      35 35 20 20 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1750.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1150
        1750 1150 0 0 35 20 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 20 20 35
        98 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2365 ordered_query1375
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1750_1197 :
    rowColumnCheck integerGrams directData pair1750 1197 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1197
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1197
      35 35 21 21 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1750.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1197
        1750 1197 0 0 35 21 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 21 35
        34 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2366 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1750_1243 :
    rowColumnCheck integerGrams directData pair1750 1243 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1243
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1243
      35 35 22 22 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1750.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1243
        1750 1243 0 0 35 22 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 22 35
        38 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2367 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1750_1288 :
    rowColumnCheck integerGrams directData pair1750 1288 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1288
      35 35 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1750.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1288
        1750 1288 0 0 35 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 23 23 35
        70 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2368 ordered_query1576
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1750_1332 :
    rowColumnCheck integerGrams directData pair1750 1332 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1332
      35 35 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1332
        1750 1332 0 0 35 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 24 24 35
        78 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2369 ordered_query1643
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_1375 :
    rowColumnCheck integerGrams directData pair1750 1375 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1375
      35 35 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1375
        1750 1375 0 0 35 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 25 25 35
        206 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2370 ordered_query1710
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_1417 :
    rowColumnCheck integerGrams directData pair1750 1417 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1417
      35 35 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1750.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1417
        1750 1417 0 0 35 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 26 26 35
        198 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2371 ordered_query1777
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1750_1458 :
    rowColumnCheck integerGrams directData pair1750 1458 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1458
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1458
      35 35 27 27 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1750.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1458
        1750 1458 0 0 35 27 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 27 27 35
        66 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2372 ordered_query1844
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1750_1498 :
    rowColumnCheck integerGrams directData pair1750 1498 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1498
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1498
      35 35 28 28 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1750.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1498
        1750 1498 0 0 35 28 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 28 35
        2 1 35 25 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2373 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1750_1537 :
    rowColumnCheck integerGrams directData pair1750 1537 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1537
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1537
      35 35 29 29 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1750.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1537
        1750 1537 0 0 35 29 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 29 35
        6 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2374 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1750_1575 :
    rowColumnCheck integerGrams directData pair1750 1575 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1575
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1575
      35 35 30 30 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1750.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1575
        1750 1575 0 0 35 30 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 30 35
        68 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2375 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1750_1612 :
    rowColumnCheck integerGrams directData pair1750 1612 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1612
      35 35 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1750.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1612
        1750 1612 0 0 35 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 31 35
        76 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2376 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1750_1648 :
    rowColumnCheck integerGrams directData pair1750 1648 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1648
      35 35 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1750.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1648
        1750 1648 0 0 35 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 32 32 35
        204 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2377 ordered_query2179
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1750_1683 :
    rowColumnCheck integerGrams directData pair1750 1683 = true := by
  apply row_decoded_column integerGrams directData pair1750 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1750 pair1683
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1750 pair1683
      35 35 33 33 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1750.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1750 pair1683
        1750 1683 0 0 35 33 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1750 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 33 33 35
        196 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2378 ordered_query2246
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
