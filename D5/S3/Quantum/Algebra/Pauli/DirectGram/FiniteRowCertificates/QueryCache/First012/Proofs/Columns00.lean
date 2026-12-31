/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0738_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/Columns00.coefficient_0738_0000
   digest: Exact coefficient_0738_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0738_0000 :
    rowColumnCheck integerGrams directData pair0738 0 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0000
      12 12 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query0738.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0000
        738 0 0 0 12 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 0 12
        64 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query0804 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_0738_0067 :
    rowColumnCheck integerGrams directData pair0738 67 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0067
      12 12 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0738.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0067
        738 67 0 0 12 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0805 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 1 1 12
        72 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0805 ordered_query0079
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0738_0133 :
    rowColumnCheck integerGrams directData pair0738 133 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0133
      12 12 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0738.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0133
        738 133 0 0 12 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0806 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 2 12
        200 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0806 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0738_0198 :
    rowColumnCheck integerGrams directData pair0738 198 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0198
      12 12 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0738.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0198
        738 198 0 0 12 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 3 12
        192 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0807 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0738_0262 :
    rowColumnCheck integerGrams directData pair0738 262 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0262
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0262
      12 12 4 4 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0738.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0262
        738 262 0 0 12 4 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 4 4 12
        68 1 30 20 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0808 ordered_query0280
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0738_0325 :
    rowColumnCheck integerGrams directData pair0738 325 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0325
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0325
      12 12 5 5 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0738.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0325
        738 325 0 0 12 5 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 5 5 12
        76 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0809 ordered_query0347
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0738_0387 :
    rowColumnCheck integerGrams directData pair0738 387 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0387
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0387
      12 12 6 6 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0738.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0387
        738 387 0 0 12 6 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0810 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 6 12
        204 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0810 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0738_0448 :
    rowColumnCheck integerGrams directData pair0738 448 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0448
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0448
      12 12 7 7 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0738.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0448
        738 448 0 0 12 7 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0811 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 7 12
        196 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0738_0508 :
    rowColumnCheck integerGrams directData pair0738 508 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0508
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0508
      12 12 8 8 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0738.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0508
        738 508 0 0 12 8 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0812 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 8 8 12
        4 1 30 20 40
        1 1 (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0812 ordered_query0548
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0738_0567 :
    rowColumnCheck integerGrams directData pair0738 567 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0567
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0567
      12 12 9 9 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0738.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0567
        738 567 0 0 12 9 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0813 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 9 9 12
        12 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0813 ordered_query0615
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0738_0625 :
    rowColumnCheck integerGrams directData pair0738 625 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0625
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0625
      12 12 10 10 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0738.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0625
        738 625 0 0 12 10 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 10 10 12
        140 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0814 ordered_query0682
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0738_0682 :
    rowColumnCheck integerGrams directData pair0738 682 = true := by
  apply row_decoded_column integerGrams directData pair0738 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0738 pair0682
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0738 pair0682
      12 12 11 11 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0738.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0738 pair0682
        738 682 0 0 12 11 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0738 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 11 11 12
        132 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0815 ordered_query0749
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
