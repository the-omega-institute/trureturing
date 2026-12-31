/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1900_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/Columns00.coefficient_1900_0000
   digest: Exact coefficient_1900_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1900_0000 :
    rowColumnCheck integerGrams directData pair1900 0 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0000
      40 40 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1900.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0000
        1900 0 0 0 40 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 0 40
        129 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2680 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1900_0067 :
    rowColumnCheck integerGrams directData pair1900 67 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0067
      40 40 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1900.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0067
        1900 67 0 0 40 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 1 40
        137 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1900_0133 :
    rowColumnCheck integerGrams directData pair1900 133 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0133
      40 40 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1900.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0133
        1900 133 0 0 40 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 2 2 40
        9 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2682 ordered_query0174
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1900_0198 :
    rowColumnCheck integerGrams directData pair1900 198 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0198
      40 40 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1900.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0198
        1900 198 0 0 40 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 3 40
        1 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2683 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1900_0262 :
    rowColumnCheck integerGrams directData pair1900 262 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0262
      40 40 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1900.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0262
        1900 262 0 0 40 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 4 4 40
        133 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2684 ordered_query0308
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1900_0325 :
    rowColumnCheck integerGrams directData pair1900 325 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0325
      40 40 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0325
        1900 325 0 0 40 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 5 5 40
        141 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2685 ordered_query0375
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0387 :
    rowColumnCheck integerGrams directData pair1900 387 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0387
      40 40 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0387
        1900 387 0 0 40 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 6 6 40
        13 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2686 ordered_query0442
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0448 :
    rowColumnCheck integerGrams directData pair1900 448 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0448
      40 40 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0448
        1900 448 0 0 40 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 7 7 40
        5 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2687 ordered_query0509
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_0508 :
    rowColumnCheck integerGrams directData pair1900 508 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0508
      40 40 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1900.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0508
        1900 508 0 0 40 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 8 8 40
        197 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2688 ordered_query0576
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1900_0567 :
    rowColumnCheck integerGrams directData pair1900 567 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0567
      40 40 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0567
        1900 567 0 0 40 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 9 9 40
        205 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2689 ordered_query0643
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0625 :
    rowColumnCheck integerGrams directData pair1900 625 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0625
      40 40 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0625
        1900 625 0 0 40 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 10 10 40
        77 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2690 ordered_query0710
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0682 :
    rowColumnCheck integerGrams directData pair1900 682 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0682
      40 40 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0682
        1900 682 0 0 40 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 11 40
        69 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2691 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
