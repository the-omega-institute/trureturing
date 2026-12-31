/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1813_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/Columns00.coefficient_1813_0000
   digest: Exact coefficient_1813_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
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

theorem coefficient_1813_0000 :
    rowColumnCheck integerGrams directData pair1813 0 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0000
      37 37 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query1813.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0000
        1813 0 0 0 37 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 0 37
        1 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_1813_0067 :
    rowColumnCheck integerGrams directData pair1813 67 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0067
      37 37 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0067
        1813 67 0 0 37 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 1 37
        9 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2480 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_0133 :
    rowColumnCheck integerGrams directData pair1813 133 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0133
      37 37 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0133
        1813 133 0 0 37 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 2 37
        137 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2481 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_0198 :
    rowColumnCheck integerGrams directData pair1813 198 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0198
      37 37 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0198
        1813 198 0 0 37 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 3 37
        129 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2482 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_0262 :
    rowColumnCheck integerGrams directData pair1813 262 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0262
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0262
      37 37 4 4 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0262
        1813 262 0 0 37 4 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 4 37
        5 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2483 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_0325 :
    rowColumnCheck integerGrams directData pair1813 325 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0325
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0325
      37 37 5 5 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0325
        1813 325 0 0 37 5 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 5 5 37
        13 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2484 ordered_query0372
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_0387 :
    rowColumnCheck integerGrams directData pair1813 387 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0387
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0387
      37 37 6 6 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0387
        1813 387 0 0 37 6 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 6 37
        141 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2485 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_0448 :
    rowColumnCheck integerGrams directData pair1813 448 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0448
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0448
      37 37 7 7 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0448
        1813 448 0 0 37 7 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 7 7 37
        133 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2486 ordered_query0506
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_0508 :
    rowColumnCheck integerGrams directData pair1813 508 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0508
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0508
      37 37 8 8 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0508
        1813 508 0 0 37 8 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 8 37
        69 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2487 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_0567 :
    rowColumnCheck integerGrams directData pair1813 567 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0567
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0567
      37 37 9 9 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0567
        1813 567 0 0 37 9 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 9 9 37
        77 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2488 ordered_query0640
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_0625 :
    rowColumnCheck integerGrams directData pair1813 625 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0625
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0625
      37 37 10 10 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0625
        1813 625 0 0 37 10 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 10 37
        205 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2489 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_0682 :
    rowColumnCheck integerGrams directData pair1813 682 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0682
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0682
      37 37 11 11 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0682
        1813 682 0 0 37 11 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 11 11 37
        197 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2490 ordered_query0774
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
