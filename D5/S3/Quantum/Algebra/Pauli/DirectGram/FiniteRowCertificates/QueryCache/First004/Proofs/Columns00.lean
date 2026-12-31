/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0262_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/Columns00.coefficient_0262_0000
   digest: Exact coefficient_0262_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0262_0000 :
    rowColumnCheck integerGrams directData pair0262 0 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0000
      4 4 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query0262.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0000
        262 0 0 0 4 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 0 4
        4 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_0262_0067 :
    rowColumnCheck integerGrams directData pair0262 67 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0067
      4 4 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0262.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0067
        262 67 0 0 4 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0269 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 1 4
        12 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0269 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0262_0133 :
    rowColumnCheck integerGrams directData pair0262 133 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0133
      4 4 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0262.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0133
        262 133 0 0 4 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 2 4
        140 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0270 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0262_0198 :
    rowColumnCheck integerGrams directData pair0262 198 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0198
      4 4 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0262.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0198
        262 198 0 0 4 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 3 4
        132 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0271 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0262_0262 :
    rowColumnCheck integerGrams directData pair0262 262 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0262
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0262
      4 4 4 4 92080178665131936392628204690
      74977988030734309407371795310
      pair_query0262.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0262
        262 262 0 0 4 4 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 4 4
        0 0 4 4 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query0272 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0272 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_0262_0325 :
    rowColumnCheck integerGrams directData pair0262 325 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0325
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0325
      4 4 5 5 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0262.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0325
        262 325 0 0 4 5 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 5 4
        8 1 1 11 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0273 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0051 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0262_0387 :
    rowColumnCheck integerGrams directData pair0262 387 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0387
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0387
      4 4 6 6 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0262.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0387
        262 387 0 0 4 6 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 6 4
        136 1 1 11 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0274 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0051 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0262_0448 :
    rowColumnCheck integerGrams directData pair0262 448 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0448
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0448
      4 4 7 7 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0262.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0448
        262 448 0 0 4 7 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 7 4
        128 1 1 11 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0275 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0051 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0262_0508 :
    rowColumnCheck integerGrams directData pair0262 508 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0508
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0508
      4 4 8 8 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0262.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0508
        262 508 0 0 4 8 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 8 4
        64 1 30 20 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0262_0567 :
    rowColumnCheck integerGrams directData pair0262 567 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0567
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0567
      4 4 9 9 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0262.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0567
        262 567 0 0 4 9 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 9 4
        72 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0262_0625 :
    rowColumnCheck integerGrams directData pair0262 625 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0625
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0625
      4 4 10 10 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0262.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0625
        262 625 0 0 4 10 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 10 4
        200 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0262_0682 :
    rowColumnCheck integerGrams directData pair0262 682 = true := by
  apply row_decoded_column integerGrams directData pair0262 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0262 pair0682
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0262 pair0682
      4 4 11 11 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0262.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0262 pair0682
        262 682 0 0 4 11 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0262 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 11 4
        192 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
