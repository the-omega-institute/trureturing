/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0448_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/Columns00.coefficient_0448_0000
   digest: Exact coefficient_0448_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0448_0000 :
    rowColumnCheck integerGrams directData pair0448 0 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0000
      7 7 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query0448.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0000
        448 0 0 0 7 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 0 0 7
        132 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query0469 ordered_query0007
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_0448_0067 :
    rowColumnCheck integerGrams directData pair0448 67 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0067
      7 7 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0448.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0067
        448 67 0 0 7 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 1 1 7
        140 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0470 ordered_query0074
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0448_0133 :
    rowColumnCheck integerGrams directData pair0448 133 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0133
      7 7 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0448.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0133
        448 133 0 0 7 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 2 2 7
        12 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0471 ordered_query0141
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0448_0198 :
    rowColumnCheck integerGrams directData pair0448 198 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0198
      7 7 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0448.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0198
        448 198 0 0 7 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 3 3 7
        4 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0472 ordered_query0208
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0448_0262 :
    rowColumnCheck integerGrams directData pair0448 262 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0262
      7 7 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0448.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0262
        448 262 0 0 7 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 4 7
        128 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0473 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0448_0325 :
    rowColumnCheck integerGrams directData pair0448 325 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0325
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0325
      7 7 5 5 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0448.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0325
        448 325 0 0 7 5 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 5 7
        136 1 31 21 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0474 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0448_0387 :
    rowColumnCheck integerGrams directData pair0448 387 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0387
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0387
      7 7 6 6 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0448.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0387
        448 387 0 0 7 6 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 6 7
        8 1 31 21 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0475 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0448_0448 :
    rowColumnCheck integerGrams directData pair0448 448 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0448
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0448
      7 7 7 7 128695636848020381690104523970
      38362529847845864109895476030
      pair_query0448.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0448
        448 448 0 0 7 7 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 7 7
        0 0 7 7 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query0476 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0476 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_0448_0508 :
    rowColumnCheck integerGrams directData pair0448 508 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0508
      7 7 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0448.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0508
        448 508 0 0 7 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 8 8 7
        192 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0477 ordered_query0543
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0448_0567 :
    rowColumnCheck integerGrams directData pair0448 567 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0567
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0567
      7 7 9 9 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0448.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0567
        448 567 0 0 7 9 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 9 9 7
        200 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0478 ordered_query0610
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0448_0625 :
    rowColumnCheck integerGrams directData pair0448 625 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0625
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0625
      7 7 10 10 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0448.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0625
        448 625 0 0 7 10 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 10 10 7
        72 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0479 ordered_query0677
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0448_0682 :
    rowColumnCheck integerGrams directData pair0448 682 = true := by
  apply row_decoded_column integerGrams directData pair0448 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0448 pair0682
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0448 pair0682
      7 7 11 11 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0448.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0448 pair0682
        448 682 0 0 7 11 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0448 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 11 11 7
        64 1 33 23 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0480 ordered_query0744
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
