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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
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

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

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

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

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

theorem coefficient_2263_1717 :
    rowColumnCheck integerGrams directData pair2263 1717 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1717
      62 62 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1717
        2263 1717 0 0 62 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 34 62
        112 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4188 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1750 :
    rowColumnCheck integerGrams directData pair2263 1750 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1750
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1750
      62 62 35 35 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1750
        2263 1750 0 0 62 35 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 35 62
        48 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4189 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2263_1782 :
    rowColumnCheck integerGrams directData pair2263 1782 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1782
      62 62 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1782
        2263 1782 0 0 62 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 36 62
        52 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4190 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1813 :
    rowColumnCheck integerGrams directData pair2263 1813 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1813
      62 62 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2263.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1813
        2263 1813 0 0 62 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 37 62
        85 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2263_1843 :
    rowColumnCheck integerGrams directData pair2263 1843 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1843
      62 62 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1843
        2263 1843 0 0 62 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 38 62
        93 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4192 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1872 :
    rowColumnCheck integerGrams directData pair2263 1872 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1872
      62 62 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1872
        2263 1872 0 0 62 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 39 62
        221 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1900 :
    rowColumnCheck integerGrams directData pair2263 1900 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1900
      62 62 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1900
        2263 1900 0 0 62 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 40 62
        213 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4194 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_1927 :
    rowColumnCheck integerGrams directData pair2263 1927 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1927
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1927
      62 62 41 41 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2263.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1927
        2263 1927 0 0 62 41 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 41 62
        81 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4195 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2263_1953 :
    rowColumnCheck integerGrams directData pair2263 1953 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1953
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1953
      62 62 42 42 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2263.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1953
        2263 1953 0 0 62 42 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 42 62
        17 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4196 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2263_1978 :
    rowColumnCheck integerGrams directData pair2263 1978 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair1978
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair1978
      62 62 43 43 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2263.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair1978
        2263 1978 0 0 62 43 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 43 62
        21 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2263_2002 :
    rowColumnCheck integerGrams directData pair2263 2002 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2002
      62 62 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2002
        2263 2002 0 0 62 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 44 62
        87 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4198 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2025 :
    rowColumnCheck integerGrams directData pair2263 2025 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2025
      62 62 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2025
        2263 2025 0 0 62 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 45 62
        119 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2047 :
    rowColumnCheck integerGrams directData pair2263 2047 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2047
      62 62 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2047
        2263 2047 0 0 62 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 46 62
        117 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4200 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2068 :
    rowColumnCheck integerGrams directData pair2263 2068 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2068
      62 62 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2263.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2068
        2263 2068 0 0 62 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 47 62
        69 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2263_2088 :
    rowColumnCheck integerGrams directData pair2263 2088 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2088
      62 62 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2088
        2263 2088 0 0 62 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 48 62
        77 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4202 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2107 :
    rowColumnCheck integerGrams directData pair2263 2107 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2107
      62 62 49 49 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2107
        2263 2107 0 0 62 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 49 62
        205 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2125 :
    rowColumnCheck integerGrams directData pair2263 2125 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2125
      62 62 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2125
        2263 2125 0 0 62 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 50 62
        197 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2142 :
    rowColumnCheck integerGrams directData pair2263 2142 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2142
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2142
      62 62 51 51 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2263.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2142
        2263 2142 0 0 62 51 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 51 62
        65 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2263_2158 :
    rowColumnCheck integerGrams directData pair2263 2158 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2158
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2158
      62 62 52 52 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2263.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2158
        2263 2158 0 0 62 52 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 52 62
        1 1 35 25 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2263_2173 :
    rowColumnCheck integerGrams directData pair2263 2173 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2173
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2173
      62 62 53 53 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2263.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2173
        2263 2173 0 0 62 53 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 53 62
        5 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4207 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2263_2187 :
    rowColumnCheck integerGrams directData pair2263 2187 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2187
      62 62 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2187
        2263 2187 0 0 62 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 54 62
        71 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2200 :
    rowColumnCheck integerGrams directData pair2263 2200 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2200
      62 62 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2200
        2263 2200 0 0 62 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 55 62
        103 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2212 :
    rowColumnCheck integerGrams directData pair2263 2212 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2212
      62 62 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query2263.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2212
        2263 2212 0 0 62 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 56 62
        101 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2263_2223 :
    rowColumnCheck integerGrams directData pair2263 2223 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2223
      62 62 57 57 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2263.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2223
        2263 2223 0 0 62 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 57 62
        68 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4211 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2263_2233 :
    rowColumnCheck integerGrams directData pair2263 2233 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2233
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2233
      62 62 58 58 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2233
        2263 2233 0 0 62 58 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 58 58 62
        76 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4212 ordered_query3948
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2242 :
    rowColumnCheck integerGrams directData pair2263 2242 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2242
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2242
      62 62 59 59 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2242
        2263 2242 0 0 62 59 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 59 62
        204 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4213 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2263_2250 :
    rowColumnCheck integerGrams directData pair2263 2250 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2250
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2250
      62 62 60 60 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2250
        2263 2250 0 0 62 60 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 60 62
        196 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4214 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2257 :
    rowColumnCheck integerGrams directData pair2263 2257 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2257
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2257
      62 62 61 61 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2263.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2257
        2263 2257 0 0 62 61 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 61 62
        64 1 29 39 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4215 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2263_2263 :
    rowColumnCheck integerGrams directData pair2263 2263 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2263
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2263
      62 62 62 62 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2263.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2263
        2263 2263 0 0 62 62 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 62 62
        0 0 62 62 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4216 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2263_2268 :
    rowColumnCheck integerGrams directData pair2263 2268 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2268
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2268
      62 62 63 63 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2263.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2268
        2263 2268 0 0 62 63 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 63 62
        4 1 29 39 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4217 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2263_2272 :
    rowColumnCheck integerGrams directData pair2263 2272 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2272
      62 62 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2272
        2263 2272 0 0 62 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 64 62
        70 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4218 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2275 :
    rowColumnCheck integerGrams directData pair2263 2275 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2275
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2275
      62 62 65 65 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2275
        2263 2275 0 0 62 65 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 65 62
        102 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4219 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2263_2277 :
    rowColumnCheck integerGrams directData pair2263 2277 = true := by
  apply row_decoded_column integerGrams directData pair2263 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2263 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2263 pair2277
      62 62 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2263.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2263 pair2277
        2263 2277 0 0 62 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2263 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 66 62
        100 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4220 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2264_0004 :
    rowColumnCheck integerGrams directData pair2264 4 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0004
    4 pair_query0004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0004
      62 63 0 4 0
      0 0 0 0
      pair_query2264.permutations pair_query0004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0004
        2264 4 4 1 19 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0004
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 4 63
        84 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4154 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 0 63
        80 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 4 62
        80 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4221 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 0 62
        84 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4225 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_0071 :
    rowColumnCheck integerGrams directData pair2264 71 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0071
    71 pair_query0071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0071
      62 63 1 5 0
      0 0 0 0
      pair_query2264.permutations pair_query0071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0071
        2264 71 4 1 19 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0071
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0381 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 1 5 63
        92 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4155 ordered_query0398
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 5 1 63
        88 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4159 ordered_query0130
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 1 5 62
        88 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4222 ordered_query0397
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 5 1 62
        92 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4226 ordered_query0129
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_0137 :
    rowColumnCheck integerGrams directData pair2264 137 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0137
    137 pair_query0137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0137
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0137
      62 63 2 6 0
      0 0 0 0
      pair_query2264.permutations pair_query0137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0137
        2264 137 4 1 19 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0137
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 6 63
        220 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 2 63
        216 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4160 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 6 62
        216 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4223 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 2 62
        220 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_0202 :
    rowColumnCheck integerGrams directData pair2264 202 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0202
    202 pair_query0202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0202
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0202
      62 63 3 7 0
      0 0 0 0
      pair_query2264.permutations pair_query0202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0202
        2264 202 4 1 19 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0202
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 3 7 63
        212 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4157 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 7 3 63
        208 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4161 ordered_query0264
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 3 7 62
        208 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4224 ordered_query0531
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 3 62
        212 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4228 ordered_query0263
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_0512 :
    rowColumnCheck integerGrams directData pair2264 512 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0512
    512 pair_query0512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0512
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0512
      62 63 8 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2264.permutations pair_query0512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0512
        2264 512 4 1 19 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0512
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 12 63
        16 1 15 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4162 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 8 63
        20 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4166 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 12 62
        20 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4229 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 8 62
        16 1 16 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4233 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0645 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2264_0571 :
    rowColumnCheck integerGrams directData pair2264 571 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0571
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0571
      62 63 9 13 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2264.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0571
        2264 571 4 1 19 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 13 63
        24 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 13 9 63
        28 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4167 ordered_query0666
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 9 13 62
        28 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4230 ordered_query0933
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 9 62
        24 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4234 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2264_0629 :
    rowColumnCheck integerGrams directData pair2264 629 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0629
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0629
      62 63 10 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2264.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0629
        2264 629 4 1 19 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 14 63
        152 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4164 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 14 10 63
        156 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4168 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 14 62
        156 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4231 ordered_query1000
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 10 62
        152 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4235 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2264_0686 :
    rowColumnCheck integerGrams directData pair2264 686 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0686
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0686
      62 63 11 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2264.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0686
        2264 686 4 1 19 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 15 63
        144 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4165 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 15 11 63
        148 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4169 ordered_query0800
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 11 15 62
        148 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4232 ordered_query1067
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 11 62
        144 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4236 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2264_0956 :
    rowColumnCheck integerGrams directData pair2264 956 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair0956
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair0956
      62 63 16 20 0
      0 0 0 0
      pair_query2264.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair0956
        2264 956 4 1 19 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 20 63
        86 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query1403
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 16 63
        82 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4174 ordered_query1135
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 16 20 62
        82 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4237 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 20 16 62
        86 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4241 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_1198 :
    rowColumnCheck integerGrams directData pair2264 1198 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair1198
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair1198
      62 63 21 22 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2264.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair1198
        2264 1198 4 1 19 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 22 63
        18 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4175 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 21 63
        22 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4176 ordered_query1470
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 21 22 62
        22 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4242 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 21 62
        18 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4243 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2264_1292 :
    rowColumnCheck integerGrams directData pair2264 1292 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair1292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair1292
      62 63 23 27 0
      0 0 0 0
      pair_query2264.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair1292
        2264 1292 4 1 19 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 27 63
        118 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query1872
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 23 63
        114 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query1604
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 23 27 62
        114 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4244 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 27 23 62
        118 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4248 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_1499 :
    rowColumnCheck integerGrams directData pair2264 1499 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair1499
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair1499
      62 63 28 29 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2264.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair1499
        2264 1499 4 1 19 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 29 63
        50 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4182 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 28 63
        54 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4183 ordered_query1939
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 28 29 62
        54 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4249 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 28 62
        50 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4250 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2264_1579 :
    rowColumnCheck integerGrams directData pair2264 1579 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair1579
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair1579
      62 63 30 34 0
      0 0 0 0
      pair_query2264.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair1579
        2264 1579 4 1 19 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 34 63
        116 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query2341
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 30 63
        112 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4188 ordered_query2073
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 30 34 62
        112 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4251 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 34 30 62
        116 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4255 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_1751 :
    rowColumnCheck integerGrams directData pair2264 1751 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair1751
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair1751
      62 63 35 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2264.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair1751
        2264 1751 4 1 19 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 36 63
        48 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4189 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 35 63
        52 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4190 ordered_query2408
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 35 36 62
        52 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4256 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 35 62
        48 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4257 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2264_1817 :
    rowColumnCheck integerGrams directData pair2264 1817 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair1817
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair1817
      62 63 37 41 0
      0 0 0 0
      pair_query2264.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair1817
        2264 1817 4 1 19 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 41 63
        85 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 37 63
        81 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 41 62
        81 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 37 62
        85 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4262 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_1954 :
    rowColumnCheck integerGrams directData pair2264 1954 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair1954
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair1954
      62 63 42 43 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2264.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair1954
        2264 1954 4 1 19 17 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 43 63
        17 1 35 26 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 42 63
        21 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 43 62
        21 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4263 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 42 62
        17 1 36 25 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1465 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2264_2072 :
    rowColumnCheck integerGrams directData pair2264 2072 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair2072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair2072
      62 63 47 51 0
      0 0 0 0
      pair_query2264.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair2072
        2264 2072 4 1 19 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 51 63
        69 2 25 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 47 63
        65 2 26 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4205 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 51 62
        65 2 25 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 47 62
        69 2 27 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2264_2159 :
    rowColumnCheck integerGrams directData pair2264 2159 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair2159
    2159 pair_query2159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair2159
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair2159
      62 63 52 53 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2264.permutations pair_query2159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair2159
        2264 2159 4 1 19 18 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query2159
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 53 63
        1 1 35 26 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 52 63
        5 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4207 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 53 62
        5 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 52 62
        1 1 36 25 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1465 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2264_2227 :
    rowColumnCheck integerGrams directData pair2264 2227 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair2227
    2227 pair_query2227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair2227
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair2227
      62 63 57 61 0
      0 0 0 0
      pair_query2264.permutations pair_query2227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair2227
        2264 2227 4 1 19 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query2227
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 61 63
        68 1 19 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0789 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 57 63
        64 1 29 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 61 62
        64 1 19 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 57 62
        68 1 39 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1569 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2264_2264 :
    rowColumnCheck integerGrams directData pair2264 2264 = true := by
  apply row_decoded_column integerGrams directData pair2264 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2264 pair2264
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2264 pair2264
      62 63 62 63 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2264.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2264 pair2264
        2264 2264 4 1 19 19 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2264 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 63 63
        0 0 62 63 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 62 63
        4 1 29 29 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 63 62
        4 1 39 39 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 62 62
        0 0 63 62 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4283 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2265_0021 :
    rowColumnCheck integerGrams directData pair2265 21 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair0021
    21 pair_query0021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair0021
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair0021
      62 64 0 21 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2265.permutations pair_query0021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair0021
        2265 21 70 2 7 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query0021
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 21 64
        84 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4154 ordered_query1471
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 0 64
        18 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4175 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 21 62
        18 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4288 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 21 0 62
        84 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4309 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2265_0280 :
    rowColumnCheck integerGrams directData pair2265 280 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair0280
    280 pair_query0280.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair0280
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair0280
      62 64 4 22 0
      0 0 0 0
      pair_query2265.permutations pair_query0280.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair0280
        2265 280 70 2 7 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query0280
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 22 64
        80 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query1538
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 4 64
        22 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4176 ordered_query0332
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 4 22 62
        22 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4292 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 22 4 62
        80 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4310 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2265_0516 :
    rowColumnCheck integerGrams directData pair2265 516 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair0516
    516 pair_query0516.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair0516
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair0516
      62 64 8 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2265.permutations pair_query0516.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair0516
        2265 516 70 2 7 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query0516
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 16 64
        16 1 15 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 8 64
        86 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4170 ordered_query0600
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 8 16 62
        86 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4296 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 8 62
        16 1 17 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0685 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2265_0575 :
    rowColumnCheck integerGrams directData pair2265 575 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair0575
    575 pair_query0575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair0575
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair0575
      62 64 9 17 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2265.permutations pair_query0575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair0575
        2265 575 70 2 7 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query0575
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 17 64
        24 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 17 9 64
        94 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4171 ordered_query0667
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 9 17 62
        94 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4297 ordered_query1201
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 9 62
        24 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4305 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2265_0633 :
    rowColumnCheck integerGrams directData pair2265 633 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair0633
    633 pair_query0633.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair0633
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair0633
      62 64 10 18 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2265.permutations pair_query0633.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair0633
        2265 633 70 2 7 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query0633
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 18 64
        152 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4164 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 18 10 64
        222 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4172 ordered_query0734
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 10 18 62
        222 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4298 ordered_query1268
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 10 62
        152 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4306 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2265_0690 :
    rowColumnCheck integerGrams directData pair2265 690 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair0690
    690 pair_query0690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair0690
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair0690
      62 64 11 19 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2265.permutations pair_query0690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair0690
        2265 690 70 2 7 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query0690
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 19 64
        144 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4165 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 19 11 64
        214 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4173 ordered_query0801
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 11 19 62
        214 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4299 ordered_query1335
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 11 62
        144 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4307 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2265_0746 :
    rowColumnCheck integerGrams directData pair2265 746 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair0746
    746 pair_query0746.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair0746
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair0746
      62 64 12 20 0
      0 0 0 0
      pair_query2265.permutations pair_query0746.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair0746
        2265 746 70 2 7 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query0746
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 20 64
        20 2 18 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query1404
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 12 64
        82 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4174 ordered_query0868
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 12 20 62
        82 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4300 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 20 12 62
        20 2 14 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4308 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2265_1300 :
    rowColumnCheck integerGrams directData pair2265 1300 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair1300
    1300 pair_query1300.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair1300
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair1300
      62 64 23 35 0
      0 0 0 0
      pair_query2265.permutations pair_query1300.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair1300
        2265 1300 70 2 7 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query1300
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 35 64
        118 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query2409
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 23 64
        48 2 15 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 35 62
        48 2 19 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4311 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 35 23 62
        118 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4323 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2265_1467 :
    rowColumnCheck integerGrams directData pair2265 1467 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair1467
    1467 pair_query1467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair1467
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair1467
      62 64 27 36 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2265.permutations pair_query1467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair1467
        2265 1467 70 2 7 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query1467
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 36 64
        114 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query2476
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 27 64
        52 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4190 ordered_query1873
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 27 36 62
        52 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4315 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 36 27 62
        114 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4324 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2265_1500 :
    rowColumnCheck integerGrams directData pair2265 1500 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair1500
    1500 pair_query1500.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair1500
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair1500
      62 64 28 30 0
      0 0 0 0
      pair_query2265.permutations pair_query1500.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair1500
        2265 1500 70 2 7 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query1500
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 30 64
        50 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 28 64
        116 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query1940
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 28 30 62
        116 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4316 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 28 62
        50 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2265_1542 :
    rowColumnCheck integerGrams directData pair2265 1542 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair1542
    1542 pair_query1542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair1542
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair1542
      62 64 29 34 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2265.permutations pair_query1542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair1542
        2265 1542 70 2 7 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query1542
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 34 64
        54 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4183 ordered_query2342
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 29 64
        112 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4188 ordered_query2007
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 29 34 62
        112 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4317 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 34 29 62
        54 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4322 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2265_1955 :
    rowColumnCheck integerGrams directData pair2265 1955 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair1955
    1955 pair_query1955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair1955
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair1955
      62 64 42 44 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2265.permutations pair_query1955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair1955
        2265 1955 70 2 7 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query1955
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 44 64
        17 1 35 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 42 64
        87 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4198 ordered_query2878
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 42 44 62
        87 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4330 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 42 62
        17 1 37 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4332 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1505 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2265_2160 :
    rowColumnCheck integerGrams directData pair2265 2160 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair2160
    2160 pair_query2160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair2160
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair2160
      62 64 52 54 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2265.permutations pair_query2160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair2160
        2265 2160 70 2 7 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query2160
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 54 64
        1 1 35 27 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 52 64
        71 3 16 14 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4208 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 54 62
        71 3 17 15 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4340 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 52 62
        1 1 37 25 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4342 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1505 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2265_2265 :
    rowColumnCheck integerGrams directData pair2265 2265 = true := by
  apply row_decoded_column integerGrams directData pair2265 pair2265
    2265 pair_query2265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2265 pair2265
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2265 pair2265
      62 64 62 64 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2265.permutations pair_query2265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2265 pair2265
        2265 2265 70 2 7 7 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2265 pair_query2265
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 64 64
        0 0 62 64 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 62 64
        70 2 7 7 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 64 62
        70 2 16 16 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4350 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 62 62
        0 0 64 62 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4350 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2266_0028 :
    rowColumnCheck integerGrams directData pair2266 28 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0028
    28 pair_query0028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0028
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0028
      62 65 0 28 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2266.permutations pair_query0028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0028
        2266 28 102 2 7 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0028
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 28 65
        84 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4154 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 0 65
        50 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4182 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 28 62
        50 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4355 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 0 62
        84 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4383 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2266_0287 :
    rowColumnCheck integerGrams directData pair2266 287 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0287
    287 pair_query0287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0287
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0287
      62 65 4 29 0
      0 0 0 0
      pair_query2266.permutations pair_query0287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0287
        2266 287 102 2 7 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0287
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 29 65
        80 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 4 65
        54 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 29 62
        54 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 4 62
        80 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2266_0523 :
    rowColumnCheck integerGrams directData pair2266 523 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0523
    523 pair_query0523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0523
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0523
      62 65 8 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2266.permutations pair_query0523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0523
        2266 523 102 2 7 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0523
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 23 65
        16 1 15 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 8 65
        118 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4177 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 23 62
        118 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4363 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 8 62
        16 1 18 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0725 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2266_0582 :
    rowColumnCheck integerGrams directData pair2266 582 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0582
    582 pair_query0582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0582
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0582
      62 65 9 24 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2266.permutations pair_query0582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0582
        2266 582 102 2 7 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0582
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 24 65
        24 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 24 9 65
        126 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4178 ordered_query0668
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 9 24 62
        126 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4364 ordered_query1670
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 9 62
        24 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4379 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2266_0640 :
    rowColumnCheck integerGrams directData pair2266 640 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0640
    640 pair_query0640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0640
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0640
      62 65 10 25 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2266.permutations pair_query0640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0640
        2266 640 102 2 7 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0640
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 25 65
        152 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4164 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 25 10 65
        254 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4179 ordered_query0735
        mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 10 25 62
        254 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4365 ordered_query1737
        mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 10 62
        152 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4380 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2266_0697 :
    rowColumnCheck integerGrams directData pair2266 697 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0697
    697 pair_query0697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0697
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0697
      62 65 11 26 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2266.permutations pair_query0697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0697
        2266 697 102 2 7 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0697
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 26 65
        144 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4165 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 26 11 65
        246 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4180 ordered_query0802
        mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 11 26 62
        246 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4366 ordered_query1804
        mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 11 62
        144 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4381 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2266_0753 :
    rowColumnCheck integerGrams directData pair2266 753 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0753
    753 pair_query0753.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0753
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0753
      62 65 12 27 0
      0 0 0 0
      pair_query2266.permutations pair_query0753.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0753
        2266 753 102 2 7 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0753
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 27 65
        20 2 18 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 12 65
        114 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 27 62
        114 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 12 62
        20 2 15 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2266_0971 :
    rowColumnCheck integerGrams directData pair2266 971 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair0971
    971 pair_query0971.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair0971
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair0971
      62 65 16 35 0
      0 0 0 0
      pair_query2266.permutations pair_query0971.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair0971
        2266 971 102 2 7 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query0971
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 35 65
        86 3 8 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query2410
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 16 65
        48 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 35 62
        48 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4371 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 35 16 62
        86 3 12 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4390 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2266_1166 :
    rowColumnCheck integerGrams directData pair2266 1166 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair1166
    1166 pair_query1166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair1166
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair1166
      62 65 20 36 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2266.permutations pair_query1166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair1166
        2266 1166 102 2 7 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query1166
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 36 65
        82 3 9 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4174 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 20 65
        52 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4190 ordered_query1405
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 20 36 62
        52 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4375 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 20 62
        82 3 12 4 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4391 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2266_1206 :
    rowColumnCheck integerGrams directData pair2266 1206 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair1206
    1206 pair_query1206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair1206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair1206
      62 65 21 30 0
      0 0 0 0
      pair_query2266.permutations pair_query1206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair1206
        2266 1206 102 2 7 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query1206
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 30 65
        18 2 15 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 21 65
        116 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4184 ordered_query1472
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 21 30 62
        116 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4376 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 21 62
        18 2 18 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4385 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2266_1255 :
    rowColumnCheck integerGrams directData pair2266 1255 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair1255
    1255 pair_query1255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair1255
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair1255
      62 65 22 34 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2266.permutations pair_query1255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair1255
        2266 1255 102 2 7 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query1255
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 34 65
        22 3 9 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4176 ordered_query2343
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 22 65
        112 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4188 ordered_query1539
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 22 34 62
        112 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4377 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 34 22 62
        22 3 12 4 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4389 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2266_1956 :
    rowColumnCheck integerGrams directData pair2266 1956 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair1956
    1956 pair_query1956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair1956
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair1956
      62 65 42 45 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2266.permutations pair_query1956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair1956
        2266 1956 102 2 7 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query1956
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 45 65
        17 1 35 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 42 65
        119 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4199 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 45 62
        119 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4397 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 42 62
        17 1 38 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4400 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1545 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2266_2161 :
    rowColumnCheck integerGrams directData pair2266 2161 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair2161
    2161 pair_query2161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair2161
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair2161
      62 65 52 55 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2266.permutations pair_query2161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair2161
        2266 2161 102 2 7 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query2161
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 55 65
        1 1 35 28 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 52 65
        103 3 16 14 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4209 ordered_query3549
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 52 55 62
        103 3 17 15 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4407 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 52 62
        1 1 38 25 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4410 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1545 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2266_2266 :
    rowColumnCheck integerGrams directData pair2266 2266 = true := by
  apply row_decoded_column integerGrams directData pair2266 pair2266
    2266 pair_query2266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2266 pair2266
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2266 pair2266
      62 65 62 65 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2266.permutations pair_query2266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2266 pair2266
        2266 2266 102 2 7 7 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2266 pair_query2266
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 65 65
        0 0 62 65 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 62 65
        102 2 7 7 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 65 62
        102 2 16 16 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4417 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 62 62
        0 0 65 62 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4417 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2267_0035 :
    rowColumnCheck integerGrams directData pair2267 35 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair0035
    35 pair_query0035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair0035
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair0035
      62 66 0 35 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2267.permutations pair_query0035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair0035
        2267 35 100 2 7 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query0035
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 35 66
        84 2 17 7 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4154 ordered_query2411
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 0 66
        48 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4189 ordered_query0066
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 0 35 62
        48 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4422 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 35 0 62
        84 2 16 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4457 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0448 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2267_0294 :
    rowColumnCheck integerGrams directData pair2267 294 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair0294
    294 pair_query0294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair0294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair0294
      62 66 4 36 0
      0 0 0 0
      pair_query2267.permutations pair_query0294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair0294
        2267 294 100 2 7 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query0294
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 36 66
        80 2 18 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query2478
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 4 66
        52 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4190 ordered_query0334
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 4 36 62
        52 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4426 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 36 4 62
        80 2 16 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4458 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0457 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2267_0530 :
    rowColumnCheck integerGrams directData pair2267 530 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair0530
    530 pair_query0530.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair0530
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair0530
      62 66 8 30 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2267.permutations pair_query0530.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair0530
        2267 530 100 2 7 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query0530
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 30 66
        16 1 15 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 30 8 66
        116 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4184 ordered_query0602
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 8 30 62
        116 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4430 ordered_query2072
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 8 62
        16 1 19 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0765 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2267_0589 :
    rowColumnCheck integerGrams directData pair2267 589 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair0589
    589 pair_query0589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair0589
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair0589
      62 66 9 31 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2267.permutations pair_query0589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair0589
        2267 589 100 2 7 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query0589
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 31 66
        24 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 31 9 66
        124 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4185 ordered_query0669
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 9 31 62
        124 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4431 ordered_query2139
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 9 62
        24 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4453 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2267_0647 :
    rowColumnCheck integerGrams directData pair2267 647 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair0647
    647 pair_query0647.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair0647
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair0647
      62 66 10 32 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2267.permutations pair_query0647.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair0647
        2267 647 100 2 7 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query0647
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 32 66
        152 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4164 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 32 10 66
        252 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4186 ordered_query0736
        First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 10 32 62
        252 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4432 ordered_query2206
        First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 10 62
        152 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4454 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2267_0704 :
    rowColumnCheck integerGrams directData pair2267 704 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair0704
    704 pair_query0704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair0704
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair0704
      62 66 11 33 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2267.permutations pair_query0704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair0704
        2267 704 100 2 7 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query0704
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 33 66
        144 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4165 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 33 11 66
        244 4 4 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4187 ordered_query0803
        First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 11 33 62
        244 4 5 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4433 ordered_query2273
        First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 11 62
        144 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4455 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2267_0760 :
    rowColumnCheck integerGrams directData pair2267 760 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair0760
    760 pair_query0760.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair0760
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair0760
      62 66 12 34 0
      0 0 0 0
      pair_query2267.permutations pair_query0760.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair0760
        2267 760 100 2 7 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query0760
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 34 66
        20 2 18 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 34 12 66
        112 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4188 ordered_query0870
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 12 34 62
        112 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4434 ordered_query2340
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 12 62
        20 2 16 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4456 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0457 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2267_0964 :
    rowColumnCheck integerGrams directData pair2267 964 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair0964
    964 pair_query0964.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair0964
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair0964
      62 66 16 28 0
      0 0 0 0
      pair_query2267.permutations pair_query0964.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair0964
        2267 964 100 2 7 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query0964
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 28 66
        86 3 8 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query1942
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 16 66
        50 2 15 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query1138
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 16 28 62
        50 2 19 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4438 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 28 16 62
        86 3 13 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4450 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2267_1159 :
    rowColumnCheck integerGrams directData pair2267 1159 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair1159
    1159 pair_query1159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair1159
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair1159
      62 66 20 29 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2267.permutations pair_query1159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair1159
        2267 1159 100 2 7 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query1159
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 29 66
        82 3 9 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4174 ordered_query2009
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 20 66
        54 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query1406
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 20 29 62
        54 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4442 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 29 20 62
        82 3 13 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4451 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2267_1199 :
    rowColumnCheck integerGrams directData pair2267 1199 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair1199
    1199 pair_query1199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair1199
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair1199
      62 66 21 23 0
      0 0 0 0
      pair_query2267.permutations pair_query1199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair1199
        2267 1199 100 2 7 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query1199
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 23 66
        18 2 15 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 21 66
        118 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query1473
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 21 23 62
        118 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4443 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 21 62
        18 2 19 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2267_1248 :
    rowColumnCheck integerGrams directData pair2267 1248 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair1248
    1248 pair_query1248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair1248
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair1248
      62 66 22 27 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2267.permutations pair_query1248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair1248
        2267 1248 100 2 7 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query1248
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 27 66
        22 3 9 5 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4176 ordered_query1875
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 22 66
        114 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4181 ordered_query1540
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 22 27 62
        114 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4444 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 27 22 62
        22 3 13 4 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4449 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2267_1957 :
    rowColumnCheck integerGrams directData pair2267 1957 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair1957
    1957 pair_query1957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair1957
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair1957
      62 66 42 46 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2267.permutations pair_query1957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair1957
        2267 1957 100 2 7 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query1957
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 46 66
        17 1 35 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 42 66
        117 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4200 ordered_query2880
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 42 46 62
        117 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4464 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 42 62
        17 1 39 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4468 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1585 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2267_2162 :
    rowColumnCheck integerGrams directData pair2267 2162 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair2162
    2162 pair_query2162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair2162
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair2162
      62 66 52 56 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2267.permutations pair_query2162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair2162
        2267 2162 100 2 7 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query2162
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 56 66
        1 1 35 29 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4206 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 52 66
        101 3 16 14 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4210 ordered_query3550
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 52 56 62
        101 3 17 15 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4474 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 52 62
        1 1 39 25 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4478 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1585 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2267_2267 :
    rowColumnCheck integerGrams directData pair2267 2267 = true := by
  apply row_decoded_column integerGrams directData pair2267 pair2267
    2267 pair_query2267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2267 pair2267
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2267 pair2267
      62 66 62 66 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2267.permutations pair_query2267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2267 pair2267
        2267 2267 100 2 7 7 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2267 pair_query2267
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 66 66
        0 0 62 66 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 62 66
        100 2 7 7 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 66 62
        100 2 16 16 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4484 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 62 62
        0 0 66 62 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4484 (by decide +kernel))
  · exact scalar063_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
