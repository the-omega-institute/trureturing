/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0067_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/Columns00.coefficient_0067_0000
   digest: Exact coefficient_0067_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Ordered001Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0067_0000 :
    rowColumnCheck integerGrams directData pair0067 0 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0000
      1 1 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query0067.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0000
        67 0 0 0 1 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 0 0 1
        8 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query0067 ordered_query0001
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_0067_0067 :
    rowColumnCheck integerGrams directData pair0067 67 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0067
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0067
      1 1 1 1 92080178665131936392628204690
      74977988030734309407371795310
      pair_query0067.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0067
        67 67 0 0 1 1 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 1 1 1
        0 0 1 1 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query0068 ordered_query0068
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0068 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_0067_0133 :
    rowColumnCheck integerGrams directData pair0067 133 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0133
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0133
      1 1 2 2 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0067.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0133
        67 133 0 0 1 2 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 2 2 1
        128 1 30 20 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0069 ordered_query0135
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0067_0198 :
    rowColumnCheck integerGrams directData pair0067 198 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0198
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0198
      1 1 3 3 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0067.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0198
        67 198 0 0 1 3 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 3 3 1
        136 1 20 30 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0070 ordered_query0202
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0067_0262 :
    rowColumnCheck integerGrams directData pair0067 262 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0262
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0262
      1 1 4 4 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0067.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0262
        67 262 0 0 1 4 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 4 4 1
        12 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0071 ordered_query0269
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0067_0325 :
    rowColumnCheck integerGrams directData pair0067 325 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0325
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0325
      1 1 5 5 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0067.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0325
        67 325 0 0 1 5 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 5 5 1
        4 1 1 11 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0072 ordered_query0336
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0051 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0067_0387 :
    rowColumnCheck integerGrams directData pair0067 387 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0387
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0387
      1 1 6 6 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0067.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0387
        67 387 0 0 1 6 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 6 6 1
        132 2 9 18 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0073 ordered_query0403
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0270 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0067_0448 :
    rowColumnCheck integerGrams directData pair0067 448 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0448
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0448
      1 1 7 7 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0067.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0448
        67 448 0 0 1 7 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 7 7 1
        140 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0074 ordered_query0470
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0067_0508 :
    rowColumnCheck integerGrams directData pair0067 508 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0508
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0508
      1 1 8 8 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0067.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0508
        67 508 0 0 1 8 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 8 8 1
        76 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0075 ordered_query0537
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0067_0567 :
    rowColumnCheck integerGrams directData pair0067 567 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0567
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0567
      1 1 9 9 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0067.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0567
        67 567 0 0 1 9 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 9 9 1
        68 1 1 11 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0076 ordered_query0604
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0051 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0067_0625 :
    rowColumnCheck integerGrams directData pair0067 625 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0625
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0625
      1 1 10 10 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0067.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0625
        67 625 0 0 1 10 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 10 10 1
        196 2 9 18 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0077 ordered_query0671
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0270 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0067_0682 :
    rowColumnCheck integerGrams directData pair0067 682 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0682
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0682
      1 1 11 11 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0067.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0682
        67 682 0 0 1 11 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 11 11 1
        204 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0078 ordered_query0738
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
