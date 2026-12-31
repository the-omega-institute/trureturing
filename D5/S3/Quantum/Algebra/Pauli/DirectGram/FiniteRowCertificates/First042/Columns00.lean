/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1953_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/Columns00.coefficient_1953_0000
   digest: Exact coefficient_1953_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Entries042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1953_0000 :
    rowColumnCheck integerGrams directData pair1953 0 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0000
      42 42 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1953.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0000
        1953 0 0 0 42 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 0 42
        69 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2814 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1953_0067 :
    rowColumnCheck integerGrams directData pair1953 67 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0067
      42 42 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0067
        1953 67 0 0 42 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 1 42
        77 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2815 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_0133 :
    rowColumnCheck integerGrams directData pair1953 133 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0133
      42 42 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0133
        1953 133 0 0 42 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2816 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 2 42
        205 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2816 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_0198 :
    rowColumnCheck integerGrams directData pair1953 198 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0198
      42 42 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0198
        1953 198 0 0 42 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 3 42
        197 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2817 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_0262 :
    rowColumnCheck integerGrams directData pair1953 262 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0262
      42 42 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1953.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0262
        1953 262 0 0 42 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 4 42
        65 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1953_0325 :
    rowColumnCheck integerGrams directData pair1953 325 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0325
      42 42 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0325
        1953 325 0 0 42 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 5 5 42
        73 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2819 ordered_query0377
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0387 :
    rowColumnCheck integerGrams directData pair1953 387 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0387
      42 42 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0387
        1953 387 0 0 42 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 6 42
        201 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2820 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0448 :
    rowColumnCheck integerGrams directData pair1953 448 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0448
      42 42 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0448
        1953 448 0 0 42 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 7 7 42
        193 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2821 ordered_query0511
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0508 :
    rowColumnCheck integerGrams directData pair1953 508 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0508
      42 42 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1953.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0508
        1953 508 0 0 42 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 8 42
        1 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2822 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1953_0567 :
    rowColumnCheck integerGrams directData pair1953 567 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0567
      42 42 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1953.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0567
        1953 567 0 0 42 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 9 9 42
        9 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2823 ordered_query0645
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1953_0625 :
    rowColumnCheck integerGrams directData pair1953 625 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0625
      42 42 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1953.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0625
        1953 625 0 0 42 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 10 42
        137 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2824 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1953_0682 :
    rowColumnCheck integerGrams directData pair1953 682 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0682
      42 42 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1953.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0682
        1953 682 0 0 42 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 11 42
        129 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2825 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
