/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2068_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Columns00.coefficient_2068_0000
   digest: Exact coefficient_2068_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2068_0000 :
    rowColumnCheck integerGrams directData pair2068 0 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0000
      47 47 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query2068.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0000
        2068 0 0 0 47 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 0 47
        17 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_2068_0067 :
    rowColumnCheck integerGrams directData pair2068 67 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0067
      47 47 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0067
        2068 67 0 0 47 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 1 47
        25 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3150 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_0133 :
    rowColumnCheck integerGrams directData pair2068 133 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0133
      47 47 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0133
        2068 133 0 0 47 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 2 47
        153 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3151 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_0198 :
    rowColumnCheck integerGrams directData pair2068 198 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0198
      47 47 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0198
        2068 198 0 0 47 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 3 47
        145 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3152 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_0262 :
    rowColumnCheck integerGrams directData pair2068 262 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0262
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0262
      47 47 4 4 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0262
        2068 262 0 0 47 4 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 4 47
        21 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3153 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_0325 :
    rowColumnCheck integerGrams directData pair2068 325 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0325
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0325
      47 47 5 5 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0325
        2068 325 0 0 47 5 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 5 47
        29 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3154 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_0387 :
    rowColumnCheck integerGrams directData pair2068 387 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0387
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0387
      47 47 6 6 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0387
        2068 387 0 0 47 6 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 6 47
        157 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3155 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_0448 :
    rowColumnCheck integerGrams directData pair2068 448 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0448
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0448
      47 47 7 7 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0448
        2068 448 0 0 47 7 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 7 47
        149 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3156 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_0508 :
    rowColumnCheck integerGrams directData pair2068 508 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0508
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0508
      47 47 8 8 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0508
        2068 508 0 0 47 8 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 8 47
        85 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3157 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_0567 :
    rowColumnCheck integerGrams directData pair2068 567 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0567
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0567
      47 47 9 9 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0567
        2068 567 0 0 47 9 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 9 9 47
        93 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3158 ordered_query0650
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_0625 :
    rowColumnCheck integerGrams directData pair2068 625 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0625
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0625
      47 47 10 10 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0625
        2068 625 0 0 47 10 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 10 47
        221 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3159 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_0682 :
    rowColumnCheck integerGrams directData pair2068 682 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0682
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0682
      47 47 11 11 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0682
        2068 682 0 0 47 11 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 11 47
        213 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3160 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
