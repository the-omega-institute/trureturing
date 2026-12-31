/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0682_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/Columns00.coefficient_0682_0000
   digest: Exact coefficient_0682_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0682_0000 :
    rowColumnCheck integerGrams directData pair0682 0 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0000
      11 11 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query0682.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0000
        682 0 0 0 11 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 0 0 11
        196 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query0737 ordered_query0011
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_0682_0067 :
    rowColumnCheck integerGrams directData pair0682 67 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0067
      11 11 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0682.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0067
        682 67 0 0 11 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 1 1 11
        204 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0738 ordered_query0078
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0682_0133 :
    rowColumnCheck integerGrams directData pair0682 133 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0133
      11 11 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0682.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0133
        682 133 0 0 11 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 2 2 11
        76 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0739 ordered_query0145
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0682_0198 :
    rowColumnCheck integerGrams directData pair0682 198 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0198
      11 11 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0682.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0198
        682 198 0 0 11 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 3 3 11
        68 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0740 ordered_query0212
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0682_0262 :
    rowColumnCheck integerGrams directData pair0682 262 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0262
      11 11 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0682.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0262
        682 262 0 0 11 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 4 4 11
        192 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0741 ordered_query0279
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0682_0325 :
    rowColumnCheck integerGrams directData pair0682 325 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0325
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0325
      11 11 5 5 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0682.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0325
        682 325 0 0 11 5 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 5 5 11
        200 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0742 ordered_query0346
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0682_0387 :
    rowColumnCheck integerGrams directData pair0682 387 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0387
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0387
      11 11 6 6 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0682.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0387
        682 387 0 0 11 6 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 6 6 11
        72 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0743 ordered_query0413
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0682_0448 :
    rowColumnCheck integerGrams directData pair0682 448 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0448
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0448
      11 11 7 7 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0682.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0448
        682 448 0 0 11 7 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 7 7 11
        64 1 23 33 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0744 ordered_query0480
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0953 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0682_0508 :
    rowColumnCheck integerGrams directData pair0682 508 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0508
      11 11 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0682.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0508
        682 508 0 0 11 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0745 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 8 8 11
        128 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0745 ordered_query0547
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0682_0567 :
    rowColumnCheck integerGrams directData pair0682 567 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0567
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0567
      11 11 9 9 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0682.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0567
        682 567 0 0 11 9 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 9 9 11
        136 1 32 22 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0746 ordered_query0614
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0682_0625 :
    rowColumnCheck integerGrams directData pair0682 625 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0625
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0625
      11 11 10 10 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0682.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0625
        682 625 0 0 11 10 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 10 10 11
        8 1 32 22 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0747 ordered_query0681
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0682_0682 :
    rowColumnCheck integerGrams directData pair0682 682 = true := by
  apply row_decoded_column integerGrams directData pair0682 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0682 pair0682
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0682 pair0682
      11 11 11 11 128695636848020381690104523970
      38362529847845864109895476030
      pair_query0682.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0682 pair0682
        682 682 0 0 11 11 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query0682 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 11 11 11
        0 0 11 11 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query0748 ordered_query0748
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0748 (by decide +kernel))
  · exact scalar065_09

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
