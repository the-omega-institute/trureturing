/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0133_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/Columns00.coefficient_0133_0000
   digest: Exact coefficient_0133_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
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

theorem coefficient_0133_0000 :
    rowColumnCheck integerGrams directData pair0133 0 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0000
      2 2 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query0133.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0000
        133 0 0 0 2 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 0 2
        136 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_0133_0067 :
    rowColumnCheck integerGrams directData pair0133 67 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0067
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0067
      2 2 1 1 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0133.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0067
        133 67 0 0 2 1 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 1 2
        128 1 20 30 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0133_0133 :
    rowColumnCheck integerGrams directData pair0133 133 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0133
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0133
      2 2 2 2 92080178665131936392628204690
      74977988030734309407371795310
      pair_query0133.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0133
        133 133 0 0 2 2 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 2 2
        0 0 2 2 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0136 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_0133_0198 :
    rowColumnCheck integerGrams directData pair0133 198 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0198
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0198
      2 2 3 3 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0133.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0198
        133 198 0 0 2 3 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 3 2
        8 1 20 30 40
        1 1 (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0133_0262 :
    rowColumnCheck integerGrams directData pair0133 262 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0262
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0262
      2 2 4 4 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0133.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0262
        133 262 0 0 2 4 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 4 2
        140 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0138 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0133_0325 :
    rowColumnCheck integerGrams directData pair0133 325 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0325
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0325
      2 2 5 5 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0133.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0325
        133 325 0 0 2 5 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 5 2
        132 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0133_0387 :
    rowColumnCheck integerGrams directData pair0133 387 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0387
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0387
      2 2 6 6 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0133.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0387
        133 387 0 0 2 6 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 6 2
        4 1 2 12 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0140 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0092 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0133_0448 :
    rowColumnCheck integerGrams directData pair0133 448 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0448
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0448
      2 2 7 7 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0133.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0448
        133 448 0 0 2 7 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 7 2
        12 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0133_0508 :
    rowColumnCheck integerGrams directData pair0133 508 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0508
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0508
      2 2 8 8 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0133.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0508
        133 508 0 0 2 8 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 8 2
        204 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0142 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0133_0567 :
    rowColumnCheck integerGrams directData pair0133 567 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0567
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0567
      2 2 9 9 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0133.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0567
        133 567 0 0 2 9 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 9 2
        196 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0133_0625 :
    rowColumnCheck integerGrams directData pair0133 625 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0625
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0625
      2 2 10 10 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0133.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0625
        133 625 0 0 2 10 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 10 2
        68 1 2 12 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0144 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0092 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0133_0682 :
    rowColumnCheck integerGrams directData pair0133 682 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair0682
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair0682
      2 2 11 11 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0133.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair0682
        133 682 0 0 2 11 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 11 2
        76 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
