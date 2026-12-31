/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First062/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First062/ColumnBatches/Batch000.coefficient_2263_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2263_0000 :
    rowColumnCheck integerGrams directData pair2263 0 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0000
      62 62 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2263.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0000
        2263 0 0 0 62 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 0 62
        84 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query4154 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2263_0067 :
    rowColumnCheck integerGrams directData pair2263 67 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0067
      62 62 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2263.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0067
        2263 67 0 0 62 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 1 1 62
        92 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4155 ordered_query0129
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2263_0133 :
    rowColumnCheck integerGrams directData pair2263 133 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0133
      62 62 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2263.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0133
        2263 133 0 0 62 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 2 62
        220 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4156 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2263_0198 :
    rowColumnCheck integerGrams directData pair2263 198 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0198
      62 62 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2263.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0198
        2263 198 0 0 62 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 3 3 62
        212 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4157 ordered_query0263
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2263_0262 :
    rowColumnCheck integerGrams directData pair2263 262 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0262
      62 62 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2263.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0262
        2263 262 0 0 62 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 4 62
        80 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2263_0325 :
    rowColumnCheck integerGrams directData pair2263 325 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0325
      62 62 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0325
        2263 325 0 0 62 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 5 5 62
        88 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4159 ordered_query0397
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_0387 :
    rowColumnCheck integerGrams directData pair2263 387 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0387
      62 62 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0387
        2263 387 0 0 62 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 6 62
        216 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4160 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_0448 :
    rowColumnCheck integerGrams directData pair2263 448 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0448
      62 62 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0448
        2263 448 0 0 62 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 7 7 62
        208 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4161 ordered_query0531
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_0508 :
    rowColumnCheck integerGrams directData pair2263 508 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0508
      62 62 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2263.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0508
        2263 508 0 0 62 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 8 62
        16 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4162 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2263_0567 :
    rowColumnCheck integerGrams directData pair2263 567 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0567
      62 62 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0567
        2263 567 0 0 62 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 9 62
        24 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_0625 :
    rowColumnCheck integerGrams directData pair2263 625 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0625
      62 62 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0625
        2263 625 0 0 62 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 10 62
        152 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4164 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_0682 :
    rowColumnCheck integerGrams directData pair2263 682 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0682
      62 62 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0682
        2263 682 0 0 62 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 11 62
        144 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4165 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_0738 :
    rowColumnCheck integerGrams directData pair2263 738 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0738
      62 62 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2263.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0738
        2263 738 0 0 62 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 12 62
        20 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2263_0793 :
    rowColumnCheck integerGrams directData pair2263 793 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0793
      62 62 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0793
        2263 793 0 0 62 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 13 13 62
        28 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4167 ordered_query0933
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_0847 :
    rowColumnCheck integerGrams directData pair2263 847 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0847
      62 62 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0847
        2263 847 0 0 62 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 14 14 62
        156 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4168 ordered_query1000
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_0900 :
    rowColumnCheck integerGrams directData pair2263 900 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0900
      62 62 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0900
        2263 900 0 0 62 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 15 15 62
        148 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4169 ordered_query1067
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_0952 :
    rowColumnCheck integerGrams directData pair2263 952 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair0952
      62 62 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2263.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair0952
        2263 952 0 0 62 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 16 62
        86 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4170 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2263_1003 :
    rowColumnCheck integerGrams directData pair2263 1003 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1003
      62 62 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1003
        2263 1003 0 0 62 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 17 17 62
        94 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4171 ordered_query1201
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2263_1053 :
    rowColumnCheck integerGrams directData pair2263 1053 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1053
      62 62 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1053
        2263 1053 0 0 62 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 18 18 62
        222 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4172 ordered_query1268
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2263_1102 :
    rowColumnCheck integerGrams directData pair2263 1102 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1102
      62 62 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1102
        2263 1102 0 0 62 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 19 19 62
        214 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4173 ordered_query1335
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2263_1150 :
    rowColumnCheck integerGrams directData pair2263 1150 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1150
      62 62 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1150
        2263 1150 0 0 62 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 20 62
        82 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4174 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1197 :
    rowColumnCheck integerGrams directData pair2263 1197 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1197
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1197
      62 62 21 21 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1197
        2263 1197 0 0 62 21 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 21 62
        18 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4175 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_1243 :
    rowColumnCheck integerGrams directData pair2263 1243 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1243
      62 62 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1243
        2263 1243 0 0 62 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 22 62
        22 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4176 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1288 :
    rowColumnCheck integerGrams directData pair2263 1288 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1288
      62 62 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2263.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1288
        2263 1288 0 0 62 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 23 62
        118 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4177 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2263_1332 :
    rowColumnCheck integerGrams directData pair2263 1332 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1332
      62 62 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1332
        2263 1332 0 0 62 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 24 24 62
        126 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4178 ordered_query1670
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2263_1375 :
    rowColumnCheck integerGrams directData pair2263 1375 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1375
      62 62 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1375
        2263 1375 0 0 62 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 25 25 62
        254 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4179 ordered_query1737
        mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2263_1417 :
    rowColumnCheck integerGrams directData pair2263 1417 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1417
      62 62 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1417
        2263 1417 0 0 62 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 26 26 62
        246 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4180 ordered_query1804
        mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2263_1458 :
    rowColumnCheck integerGrams directData pair2263 1458 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1458
      62 62 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1458
        2263 1458 0 0 62 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 27 62
        114 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1498 :
    rowColumnCheck integerGrams directData pair2263 1498 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1498
      62 62 28 28 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1498
        2263 1498 0 0 62 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 28 62
        50 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4182 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_1537 :
    rowColumnCheck integerGrams directData pair2263 1537 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1537
      62 62 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1537
        2263 1537 0 0 62 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 29 62
        54 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1575 :
    rowColumnCheck integerGrams directData pair2263 1575 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1575
      62 62 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2263.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1575
        2263 1575 0 0 62 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 30 62
        116 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4184 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2263_1612 :
    rowColumnCheck integerGrams directData pair2263 1612 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1612
      62 62 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1612
        2263 1612 0 0 62 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 31 31 62
        124 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4185 ordered_query2139
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2263_1648 :
    rowColumnCheck integerGrams directData pair2263 1648 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1648
      62 62 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1648
        2263 1648 0 0 62 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 32 32 62
        252 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4186 ordered_query2206
        First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2263_1683 :
    rowColumnCheck integerGrams directData pair2263 1683 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1683
      62 62 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2263.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1683
        2263 1683 0 0 62 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 33 33 62
        244 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4187 ordered_query2273
        First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
