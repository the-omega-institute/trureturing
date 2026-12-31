/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch000.coefficient_1683_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1683_0000 :
    rowColumnCheck integerGrams directData pair1683 0 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0000
      33 33 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1683.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0000
        1683 0 0 0 33 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 0 33
        160 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2211 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1683_0067 :
    rowColumnCheck integerGrams directData pair1683 67 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0067
      33 33 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1683.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0067
        1683 67 0 0 33 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 1 33
        168 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1683_0133 :
    rowColumnCheck integerGrams directData pair1683 133 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0133
      33 33 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1683.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0133
        1683 133 0 0 33 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 2 33
        40 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1683_0198 :
    rowColumnCheck integerGrams directData pair1683 198 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0198
      33 33 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1683.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0198
        1683 198 0 0 33 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 3 33
        32 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2214 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1683_0262 :
    rowColumnCheck integerGrams directData pair1683 262 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0262
      33 33 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1683.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0262
        1683 262 0 0 33 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 4 4 33
        164 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2215 ordered_query0301
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1683_0325 :
    rowColumnCheck integerGrams directData pair1683 325 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0325
      33 33 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0325
        1683 325 0 0 33 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 5 33
        172 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2216 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_0387 :
    rowColumnCheck integerGrams directData pair1683 387 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0387
      33 33 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0387
        1683 387 0 0 33 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 6 6 33
        44 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2217 ordered_query0435
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_0448 :
    rowColumnCheck integerGrams directData pair1683 448 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0448
      33 33 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1683.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0448
        1683 448 0 0 33 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 7 33
        36 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2218 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1683_0508 :
    rowColumnCheck integerGrams directData pair1683 508 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0508
      33 33 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1683.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0508
        1683 508 0 0 33 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 8 8 33
        228 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2219 ordered_query0569
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1683_0567 :
    rowColumnCheck integerGrams directData pair1683 567 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0567
      33 33 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0567
        1683 567 0 0 33 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 9 33
        236 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2220 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_0625 :
    rowColumnCheck integerGrams directData pair1683 625 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0625
      33 33 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0625
        1683 625 0 0 33 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 10 10 33
        108 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2221 ordered_query0703
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_0682 :
    rowColumnCheck integerGrams directData pair1683 682 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0682
      33 33 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1683.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0682
        1683 682 0 0 33 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 11 33
        100 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2222 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1683_0738 :
    rowColumnCheck integerGrams directData pair1683 738 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0738
      33 33 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1683.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0738
        1683 738 0 0 33 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 12 12 33
        224 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2223 ordered_query0837
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1683_0793 :
    rowColumnCheck integerGrams directData pair1683 793 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0793
      33 33 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0793
        1683 793 0 0 33 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 13 13 33
        232 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2224 ordered_query0904
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_0847 :
    rowColumnCheck integerGrams directData pair1683 847 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0847
      33 33 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0847
        1683 847 0 0 33 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 14 14 33
        104 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2225 ordered_query0971
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_0900 :
    rowColumnCheck integerGrams directData pair1683 900 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0900
      33 33 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1683.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0900
        1683 900 0 0 33 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 15 33
        96 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2226 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1683_0952 :
    rowColumnCheck integerGrams directData pair1683 952 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair0952
      33 33 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1683.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair0952
        1683 952 0 0 33 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 16 33
        162 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1683_1003 :
    rowColumnCheck integerGrams directData pair1683 1003 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1003
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1003
      33 33 17 17 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1683.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1003
        1683 1003 0 0 33 17 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 17 33
        170 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2228 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1683_1053 :
    rowColumnCheck integerGrams directData pair1683 1053 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1053
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1053
      33 33 18 18 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1683.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1053
        1683 1053 0 0 33 18 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 18 18 33
        42 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2229 ordered_query1239
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1683_1102 :
    rowColumnCheck integerGrams directData pair1683 1102 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1102
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1102
      33 33 19 19 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1683.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1102
        1683 1102 0 0 33 19 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 19 33
        34 1 33 23 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2230 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1683_1150 :
    rowColumnCheck integerGrams directData pair1683 1150 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1150
      33 33 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1150
        1683 1150 0 0 33 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 20 20 33
        166 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2231 ordered_query1373
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_1197 :
    rowColumnCheck integerGrams directData pair1683 1197 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1197
      33 33 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1197
        1683 1197 0 0 33 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 21 21 33
        230 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2232 ordered_query1440
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_1243 :
    rowColumnCheck integerGrams directData pair1683 1243 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1243
      33 33 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1243
        1683 1243 0 0 33 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 22 22 33
        226 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2233 ordered_query1507
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_1288 :
    rowColumnCheck integerGrams directData pair1683 1288 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1288
      33 33 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1683.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1288
        1683 1288 0 0 33 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 23 33
        130 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2234 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1683_1332 :
    rowColumnCheck integerGrams directData pair1683 1332 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1332
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1332
      33 33 24 24 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1683.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1332
        1683 1332 0 0 33 24 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 24 33
        138 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2235 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1683_1375 :
    rowColumnCheck integerGrams directData pair1683 1375 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1375
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1375
      33 33 25 25 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1683.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1375
        1683 1375 0 0 33 25 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 25 25 33
        10 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2236 ordered_query1708
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1683_1417 :
    rowColumnCheck integerGrams directData pair1683 1417 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1417
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1417
      33 33 26 26 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1683.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1417
        1683 1417 0 0 33 26 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 26 33
        2 1 33 23 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2237 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1683_1458 :
    rowColumnCheck integerGrams directData pair1683 1458 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1458
      33 33 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1458
        1683 1458 0 0 33 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 27 33
        134 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2238 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_1498 :
    rowColumnCheck integerGrams directData pair1683 1498 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1498
      33 33 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1498
        1683 1498 0 0 33 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 28 28 33
        198 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2239 ordered_query1909
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_1537 :
    rowColumnCheck integerGrams directData pair1683 1537 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1537
      33 33 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1537
        1683 1537 0 0 33 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 29 29 33
        194 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2240 ordered_query1976
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_1575 :
    rowColumnCheck integerGrams directData pair1683 1575 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1575
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1575
      33 33 30 30 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1683.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1575
        1683 1575 0 0 33 30 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 30 33
        128 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2241 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1683_1612 :
    rowColumnCheck integerGrams directData pair1683 1612 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1612
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1612
      33 33 31 31 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1683.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1612
        1683 1612 0 0 33 31 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 31 33
        136 1 36 26 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2242 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1683_1648 :
    rowColumnCheck integerGrams directData pair1683 1648 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1648
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1648
      33 33 32 32 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1683.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1648
        1683 1648 0 0 33 32 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 32 33
        8 1 36 26 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2243 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1683_1683 :
    rowColumnCheck integerGrams directData pair1683 1683 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair1683
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair1683
      33 33 33 33 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1683.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair1683
        1683 1683 0 0 33 33 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 33 33
        0 0 33 33 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2244 (by decide +kernel))
  · exact scalar065_09

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
