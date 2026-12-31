/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0508_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/Columns00.coefficient_0508_0000
   digest: Exact coefficient_0508_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_0000 :
    rowColumnCheck integerGrams directData pair0508 0 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0000
      8 8 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query0508.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0000
        508 0 0 0 8 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 0 8
        68 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_0508_0067 :
    rowColumnCheck integerGrams directData pair0508 67 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0067
      8 8 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0067
        508 67 0 0 8 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 1 8
        76 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_0133 :
    rowColumnCheck integerGrams directData pair0508 133 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0133
      8 8 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0133
        508 133 0 0 8 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 2 8
        204 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_0198 :
    rowColumnCheck integerGrams directData pair0508 198 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0198
      8 8 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0198
        508 198 0 0 8 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 3 8
        196 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_0262 :
    rowColumnCheck integerGrams directData pair0508 262 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0262
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0262
      8 8 4 4 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0508.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0262
        508 262 0 0 8 4 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 4 8
        64 1 20 30 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0508_0325 :
    rowColumnCheck integerGrams directData pair0508 325 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0325
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0325
      8 8 5 5 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0325
        508 325 0 0 8 5 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 5 8
        72 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0387 :
    rowColumnCheck integerGrams directData pair0508 387 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0387
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0387
      8 8 6 6 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0387
        508 387 0 0 8 6 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 6 8
        200 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0448 :
    rowColumnCheck integerGrams directData pair0508 448 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0448
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0448
      8 8 7 7 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0448
        508 448 0 0 8 7 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 7 8
        192 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0508 :
    rowColumnCheck integerGrams directData pair0508 508 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0508
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0508
      8 8 8 8 92080178665131936392628204690
      74977988030734309407371795310
      pair_query0508.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0508
        508 508 0 0 8 8 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 8 8
        0 0 8 8 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0544 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_0508_0567 :
    rowColumnCheck integerGrams directData pair0508 567 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0567
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0567
      8 8 9 9 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0567
        508 567 0 0 8 9 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 9 8
        8 1 2 12 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0092 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_0625 :
    rowColumnCheck integerGrams directData pair0508 625 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0625
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0625
      8 8 10 10 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0625
        508 625 0 0 8 10 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 10 8
        136 1 2 12 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0092 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_0682 :
    rowColumnCheck integerGrams directData pair0508 682 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0682
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0682
      8 8 11 11 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0682
        508 682 0 0 8 11 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 11 8
        128 1 2 12 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0092 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
