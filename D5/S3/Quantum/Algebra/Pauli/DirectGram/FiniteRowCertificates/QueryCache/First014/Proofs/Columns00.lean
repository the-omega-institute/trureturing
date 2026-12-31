/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0847_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/Columns00.coefficient_0847_0000
   digest: Exact coefficient_0847_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0847_0000 :
    rowColumnCheck integerGrams directData pair0847 0 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0000
      14 14 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query0847.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0000
        847 0 0 0 14 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 0 14
        200 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query0938 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_0847_0067 :
    rowColumnCheck integerGrams directData pair0847 67 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0067
      14 14 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0847.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0067
        847 67 0 0 14 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0939 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 1 1 14
        192 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0939 ordered_query0081
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0847_0133 :
    rowColumnCheck integerGrams directData pair0847 133 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0133
      14 14 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0847.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0133
        847 133 0 0 14 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0940 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 2 14
        64 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0940 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0847_0198 :
    rowColumnCheck integerGrams directData pair0847 198 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0198
      14 14 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0847.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0198
        847 198 0 0 14 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0941 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 3 14
        72 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0847_0262 :
    rowColumnCheck integerGrams directData pair0847 262 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0262
      14 14 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0847.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0262
        847 262 0 0 14 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0942 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 4 14
        204 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0942 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0847_0325 :
    rowColumnCheck integerGrams directData pair0847 325 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0325
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0325
      14 14 5 5 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0847.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0325
        847 325 0 0 14 5 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0943 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 5 5 14
        196 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0943 ordered_query0349
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0847_0387 :
    rowColumnCheck integerGrams directData pair0847 387 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0387
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0387
      14 14 6 6 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0847.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0387
        847 387 0 0 14 6 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0944 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 6 14
        68 1 32 22 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0944 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0847_0448 :
    rowColumnCheck integerGrams directData pair0847 448 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0448
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0448
      14 14 7 7 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0847.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0448
        847 448 0 0 14 7 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 7 14
        76 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0847_0508 :
    rowColumnCheck integerGrams directData pair0847 508 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0508
      14 14 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0847.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0508
        847 508 0 0 14 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 8 8 14
        140 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0946 ordered_query0550
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0847_0567 :
    rowColumnCheck integerGrams directData pair0847 567 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0567
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0567
      14 14 9 9 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0847.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0567
        847 567 0 0 14 9 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0947 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 9 9 14
        132 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0947 ordered_query0617
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0847_0625 :
    rowColumnCheck integerGrams directData pair0847 625 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0625
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0625
      14 14 10 10 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0847.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0625
        847 625 0 0 14 10 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0948 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 10 14
        4 1 32 22 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0948 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0847_0682 :
    rowColumnCheck integerGrams directData pair0847 682 = true := by
  apply row_decoded_column integerGrams directData pair0847 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0682
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0847 pair0682
      14 14 11 11 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0847.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0847 pair0682
        847 682 0 0 14 11 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0847 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0949 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 11 14
        12 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0949 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
