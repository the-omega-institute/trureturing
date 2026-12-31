/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0793_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/Columns00.coefficient_0793_0000
   digest: Exact coefficient_0793_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0793_0000 :
    rowColumnCheck integerGrams directData pair0793 0 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0000
      13 13 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query0793.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0000
        793 0 0 0 13 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0871 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 0 13
        72 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query0871 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_0793_0067 :
    rowColumnCheck integerGrams directData pair0793 67 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0067
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0067
      13 13 1 1 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0793.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0067
        793 67 0 0 13 1 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 1 13
        64 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0872 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0793_0133 :
    rowColumnCheck integerGrams directData pair0793 133 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0133
      13 13 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0793.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0133
        793 133 0 0 13 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 2 13
        192 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0793_0198 :
    rowColumnCheck integerGrams directData pair0793 198 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0198
      13 13 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0793.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0198
        793 198 0 0 13 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0874 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 3 3 13
        200 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0874 ordered_query0214
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0793_0262 :
    rowColumnCheck integerGrams directData pair0793 262 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0262
      13 13 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0793.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0262
        793 262 0 0 13 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 4 4 13
        76 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0875 ordered_query0281
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0793_0325 :
    rowColumnCheck integerGrams directData pair0793 325 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0325
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0325
      13 13 5 5 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0793.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0325
        793 325 0 0 13 5 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 5 13
        68 1 31 21 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0876 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0793_0387 :
    rowColumnCheck integerGrams directData pair0793 387 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0387
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0387
      13 13 6 6 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0793.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0387
        793 387 0 0 13 6 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0877 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 6 6 13
        196 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0877 ordered_query0415
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0793_0448 :
    rowColumnCheck integerGrams directData pair0793 448 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0448
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0448
      13 13 7 7 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0793.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0448
        793 448 0 0 13 7 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0878 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 7 7 13
        204 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0878 ordered_query0482
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0793_0508 :
    rowColumnCheck integerGrams directData pair0793 508 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0508
      13 13 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0793.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0508
        793 508 0 0 13 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0879 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 8 8 13
        12 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0879 ordered_query0549
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0793_0567 :
    rowColumnCheck integerGrams directData pair0793 567 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0567
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0567
      13 13 9 9 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0793.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0567
        793 567 0 0 13 9 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 9 13
        4 1 31 21 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0880 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0793_0625 :
    rowColumnCheck integerGrams directData pair0793 625 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0625
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0625
      13 13 10 10 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0793.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0625
        793 625 0 0 13 10 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0881 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 10 10 13
        132 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0881 ordered_query0683
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0793_0682 :
    rowColumnCheck integerGrams directData pair0793 682 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair0682
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair0682
      13 13 11 11 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0793.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair0682
        793 682 0 0 13 11 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 11 11 13
        140 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0882 ordered_query0750
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
