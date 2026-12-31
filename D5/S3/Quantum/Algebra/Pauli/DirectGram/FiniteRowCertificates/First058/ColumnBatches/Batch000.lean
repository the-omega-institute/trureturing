/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First058/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First058/ColumnBatches/Batch000.coefficient_2233_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2233_0000 :
    rowColumnCheck integerGrams directData pair2233 0 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0000
      58 58 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2233.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0000
        2233 0 0 0 58 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3886 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 0 58
        24 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3886 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2233_0067 :
    rowColumnCheck integerGrams directData pair2233 67 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0067
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0067
      58 58 1 1 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2233.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0067
        2233 67 0 0 58 1 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3887 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 1 58
        16 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3887 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2233_0133 :
    rowColumnCheck integerGrams directData pair2233 133 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0133
      58 58 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2233.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0133
        2233 133 0 0 58 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3888 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 2 58
        144 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3888 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2233_0198 :
    rowColumnCheck integerGrams directData pair2233 198 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0198
      58 58 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2233.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0198
        2233 198 0 0 58 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3889 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 3 58
        152 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2233_0262 :
    rowColumnCheck integerGrams directData pair2233 262 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0262
      58 58 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2233.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0262
        2233 262 0 0 58 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3890 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 4 4 58
        28 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3890 ordered_query0326
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2233_0325 :
    rowColumnCheck integerGrams directData pair2233 325 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0325
      58 58 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0325
        2233 325 0 0 58 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3891 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 5 58
        20 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3891 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_0387 :
    rowColumnCheck integerGrams directData pair2233 387 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0387
      58 58 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0387
        2233 387 0 0 58 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 6 6 58
        148 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3892 ordered_query0460
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_0448 :
    rowColumnCheck integerGrams directData pair2233 448 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0448
      58 58 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0448
        2233 448 0 0 58 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3893 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 7 7 58
        156 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3893 ordered_query0527
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_0508 :
    rowColumnCheck integerGrams directData pair2233 508 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0508
      58 58 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2233.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0508
        2233 508 0 0 58 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 8 8 58
        92 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3894 ordered_query0594
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2233_0567 :
    rowColumnCheck integerGrams directData pair2233 567 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0567
      58 58 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0567
        2233 567 0 0 58 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3895 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 9 9 58
        84 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3895 ordered_query0661
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_0625 :
    rowColumnCheck integerGrams directData pair2233 625 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0625
      58 58 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0625
        2233 625 0 0 58 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3896 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 10 10 58
        212 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3896 ordered_query0728
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_0682 :
    rowColumnCheck integerGrams directData pair2233 682 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0682
      58 58 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0682
        2233 682 0 0 58 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3897 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 11 11 58
        220 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3897 ordered_query0795
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_0738 :
    rowColumnCheck integerGrams directData pair2233 738 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0738
      58 58 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2233.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0738
        2233 738 0 0 58 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3898 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 12 12 58
        88 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3898 ordered_query0862
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2233_0793 :
    rowColumnCheck integerGrams directData pair2233 793 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0793
      58 58 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0793
        2233 793 0 0 58 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3899 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 13 13 58
        80 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3899 ordered_query0929
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_0847 :
    rowColumnCheck integerGrams directData pair2233 847 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0847
      58 58 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0847
        2233 847 0 0 58 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 14 14 58
        208 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3900 ordered_query0996
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_0900 :
    rowColumnCheck integerGrams directData pair2233 900 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0900
      58 58 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0900
        2233 900 0 0 58 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3901 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 15 15 58
        216 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3901 ordered_query1063
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_0952 :
    rowColumnCheck integerGrams directData pair2233 952 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair0952
      58 58 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2233.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair0952
        2233 952 0 0 58 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 16 16 58
        26 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3902 ordered_query1130
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2233_1003 :
    rowColumnCheck integerGrams directData pair2233 1003 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1003
      58 58 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1003
        2233 1003 0 0 58 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 17 58
        18 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3903 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_1053 :
    rowColumnCheck integerGrams directData pair2233 1053 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1053
      58 58 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1053
        2233 1053 0 0 58 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3904 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 18 18 58
        146 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3904 ordered_query1264
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_1102 :
    rowColumnCheck integerGrams directData pair2233 1102 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1102
      58 58 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1102
        2233 1102 0 0 58 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 19 19 58
        154 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3905 ordered_query1331
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_1150 :
    rowColumnCheck integerGrams directData pair2233 1150 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1150
      58 58 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1150
        2233 1150 0 0 58 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3906 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 20 20 58
        30 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3906 ordered_query1398
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1197 :
    rowColumnCheck integerGrams directData pair2233 1197 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1197
      58 58 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1197
        2233 1197 0 0 58 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3907 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 21 21 58
        94 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3907 ordered_query1465
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1243 :
    rowColumnCheck integerGrams directData pair2233 1243 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1243
      58 58 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1243
        2233 1243 0 0 58 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 22 22 58
        90 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3908 ordered_query1532
        mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1288 :
    rowColumnCheck integerGrams directData pair2233 1288 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1288
      58 58 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2233.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1288
        2233 1288 0 0 58 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3909 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 23 23 58
        58 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3909 ordered_query1599
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2233_1332 :
    rowColumnCheck integerGrams directData pair2233 1332 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1332
      58 58 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1332
        2233 1332 0 0 58 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3910 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 24 58
        50 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3910 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_1375 :
    rowColumnCheck integerGrams directData pair2233 1375 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1375
      58 58 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1375
        2233 1375 0 0 58 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3911 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 25 58
        178 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3911 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_1417 :
    rowColumnCheck integerGrams directData pair2233 1417 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1417
      58 58 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1417
        2233 1417 0 0 58 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3912 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 26 58
        186 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3912 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_1458 :
    rowColumnCheck integerGrams directData pair2233 1458 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1458
      58 58 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1458
        2233 1458 0 0 58 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 27 27 58
        62 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3913 ordered_query1867
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1498 :
    rowColumnCheck integerGrams directData pair2233 1498 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1498
      58 58 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1498
        2233 1498 0 0 58 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 28 28 58
        126 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3914 ordered_query1934
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1537 :
    rowColumnCheck integerGrams directData pair2233 1537 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1537
      58 58 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1537
        2233 1537 0 0 58 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3915 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 29 29 58
        122 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3915 ordered_query2001
        mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1575 :
    rowColumnCheck integerGrams directData pair2233 1575 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1575
      58 58 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2233.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1575
        2233 1575 0 0 58 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 30 30 58
        56 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3916 ordered_query2068
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2233_1612 :
    rowColumnCheck integerGrams directData pair2233 1612 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1612
      58 58 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1612
        2233 1612 0 0 58 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 31 58
        48 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3917 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_1648 :
    rowColumnCheck integerGrams directData pair2233 1648 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1648
      58 58 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1648
        2233 1648 0 0 58 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3918 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 32 32 58
        176 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3918 ordered_query2202
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_1683 :
    rowColumnCheck integerGrams directData pair2233 1683 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1683
      58 58 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1683
        2233 1683 0 0 58 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 33 33 58
        184 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3919 ordered_query2269
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
