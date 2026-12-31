/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0952_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/Columns00.coefficient_0952_0000
   digest: Exact coefficient_0952_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0952_0000 :
    rowColumnCheck integerGrams directData pair0952 0 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0000
      16 16 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query0952.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0000
        952 0 0 0 16 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 0 16
        2 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query1072 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_0952_0067 :
    rowColumnCheck integerGrams directData pair0952 67 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0067
      16 16 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0952.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0067
        952 67 0 0 16 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 1 16
        10 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1073 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0952_0133 :
    rowColumnCheck integerGrams directData pair0952 133 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0133
      16 16 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0952.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0133
        952 133 0 0 16 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 2 16
        138 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1074 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0952_0198 :
    rowColumnCheck integerGrams directData pair0952 198 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0198
      16 16 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0952.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0198
        952 198 0 0 16 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 3 3 16
        130 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1075 ordered_query0217
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0952_0262 :
    rowColumnCheck integerGrams directData pair0952 262 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0262
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0262
      16 16 4 4 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0952.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0262
        952 262 0 0 16 4 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 4 16
        6 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1076 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0952_0325 :
    rowColumnCheck integerGrams directData pair0952 325 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0325
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0325
      16 16 5 5 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0325
        952 325 0 0 16 5 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 5 5 16
        14 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1077 ordered_query0351
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0952_0387 :
    rowColumnCheck integerGrams directData pair0952 387 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0387
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0387
      16 16 6 6 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0387
        952 387 0 0 16 6 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 6 6 16
        142 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1078 ordered_query0418
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0952_0448 :
    rowColumnCheck integerGrams directData pair0952 448 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0448
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0448
      16 16 7 7 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0448
        952 448 0 0 16 7 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 7 7 16
        134 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1079 ordered_query0485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0952_0508 :
    rowColumnCheck integerGrams directData pair0952 508 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0508
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0508
      16 16 8 8 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0952.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0508
        952 508 0 0 16 8 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 8 16
        70 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1080 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0952_0567 :
    rowColumnCheck integerGrams directData pair0952 567 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0567
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0567
      16 16 9 9 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0567
        952 567 0 0 16 9 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 9 9 16
        78 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1081 ordered_query0619
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0952_0625 :
    rowColumnCheck integerGrams directData pair0952 625 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0625
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0625
      16 16 10 10 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0625
        952 625 0 0 16 10 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 10 10 16
        206 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1082 ordered_query0686
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0952_0682 :
    rowColumnCheck integerGrams directData pair0952 682 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0682
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0682
      16 16 11 11 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0682
        952 682 0 0 16 11 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 11 11 16
        198 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1083 ordered_query0753
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
