/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0625_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/Columns00.coefficient_0625_0000
   digest: Exact coefficient_0625_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0625_0000 :
    rowColumnCheck integerGrams directData pair0625 0 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0000
      10 10 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query0625.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0000
        625 0 0 0 10 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0670 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 0 10
        204 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query0670 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_0625_0067 :
    rowColumnCheck integerGrams directData pair0625 67 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0067
      10 10 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0625.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0067
        625 67 0 0 10 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 1 10
        196 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0625_0133 :
    rowColumnCheck integerGrams directData pair0625 133 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0133
      10 10 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0625.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0133
        625 133 0 0 10 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 2 10
        68 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0672 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0625_0198 :
    rowColumnCheck integerGrams directData pair0625 198 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0198
      10 10 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0625.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0198
        625 198 0 0 10 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 3 10
        76 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0673 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0625_0262 :
    rowColumnCheck integerGrams directData pair0625 262 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0262
      10 10 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0625.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0262
        625 262 0 0 10 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 4 10
        200 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0625_0325 :
    rowColumnCheck integerGrams directData pair0625 325 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0325
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0325
      10 10 5 5 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0625.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0325
        625 325 0 0 10 5 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 5 10
        192 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0625_0387 :
    rowColumnCheck integerGrams directData pair0625 387 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0387
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0387
      10 10 6 6 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0625.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0387
        625 387 0 0 10 6 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 6 10
        64 1 22 32 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0625_0448 :
    rowColumnCheck integerGrams directData pair0625 448 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0448
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0448
      10 10 7 7 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0625.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0448
        625 448 0 0 10 7 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 7 10
        72 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0625_0508 :
    rowColumnCheck integerGrams directData pair0625 508 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0508
      10 10 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0625.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0508
        625 508 0 0 10 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 8 10
        136 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0678 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0625_0567 :
    rowColumnCheck integerGrams directData pair0625 567 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0567
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0567
      10 10 9 9 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0625.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0567
        625 567 0 0 10 9 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 9 10
        128 1 22 32 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0679 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0625_0625 :
    rowColumnCheck integerGrams directData pair0625 625 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0625
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0625
      10 10 10 10 128695636848020381690104523970
      38362529847845864109895476030
      pair_query0625.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0625
        625 625 0 0 10 10 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 10 10
        0 0 10 10 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query0680 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0680 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_0625_0682 :
    rowColumnCheck integerGrams directData pair0625 682 = true := by
  apply row_decoded_column integerGrams directData pair0625 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0625 pair0682
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0625 pair0682
      10 10 11 11 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0625.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0625 pair0682
        625 682 0 0 10 11 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0625 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 11 10
        8 1 22 32 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
