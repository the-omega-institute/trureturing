/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch000.coefficient_1813_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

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

theorem coefficient_1813_0738 :
    rowColumnCheck integerGrams directData pair1813 738 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0738
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0738
      37 37 12 12 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0738
        1813 738 0 0 37 12 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 12 37
        65 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2491 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_0793 :
    rowColumnCheck integerGrams directData pair1813 793 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0793
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0793
      37 37 13 13 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0793
        1813 793 0 0 37 13 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 13 13 37
        73 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2492 ordered_query0908
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_0847 :
    rowColumnCheck integerGrams directData pair1813 847 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0847
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0847
      37 37 14 14 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0847
        1813 847 0 0 37 14 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 14 37
        201 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2493 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_0900 :
    rowColumnCheck integerGrams directData pair1813 900 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0900
      37 37 15 15 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0900
        1813 900 0 0 37 15 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 15 15 37
        193 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2494 ordered_query1042
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_0952 :
    rowColumnCheck integerGrams directData pair1813 952 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair0952
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair0952
      37 37 16 16 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair0952
        1813 952 0 0 37 16 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 16 37
        3 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2495 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_1003 :
    rowColumnCheck integerGrams directData pair1813 1003 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1003
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1003
      37 37 17 17 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1003
        1813 1003 0 0 37 17 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 17 37
        11 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2496 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1053 :
    rowColumnCheck integerGrams directData pair1813 1053 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1053
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1053
      37 37 18 18 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1053
        1813 1053 0 0 37 18 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 18 37
        139 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2497 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1102 :
    rowColumnCheck integerGrams directData pair1813 1102 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1102
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1102
      37 37 19 19 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1102
        1813 1102 0 0 37 19 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 19 37
        131 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2498 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1150 :
    rowColumnCheck integerGrams directData pair1813 1150 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1150
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1150
      37 37 20 20 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1150
        1813 1150 0 0 37 20 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 20 37
        7 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2499 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1197 :
    rowColumnCheck integerGrams directData pair1813 1197 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1197
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1197
      37 37 21 21 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1197
        1813 1197 0 0 37 21 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 21 37
        71 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2500 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1243 :
    rowColumnCheck integerGrams directData pair1813 1243 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1243
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1243
      37 37 22 22 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1243
        1813 1243 0 0 37 22 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 22 37
        67 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2501 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1288 :
    rowColumnCheck integerGrams directData pair1813 1288 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1288
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1288
      37 37 23 23 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1288
        1813 1288 0 0 37 23 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 23 37
        35 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2502 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_1332 :
    rowColumnCheck integerGrams directData pair1813 1332 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1332
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1332
      37 37 24 24 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1332
        1813 1332 0 0 37 24 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 24 37
        43 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2503 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1375 :
    rowColumnCheck integerGrams directData pair1813 1375 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1375
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1375
      37 37 25 25 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1375
        1813 1375 0 0 37 25 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 25 37
        171 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2504 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1417 :
    rowColumnCheck integerGrams directData pair1813 1417 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1417
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1417
      37 37 26 26 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1417
        1813 1417 0 0 37 26 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 26 37
        163 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2505 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1458 :
    rowColumnCheck integerGrams directData pair1813 1458 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1458
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1458
      37 37 27 27 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1458
        1813 1458 0 0 37 27 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 27 37
        39 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2506 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1498 :
    rowColumnCheck integerGrams directData pair1813 1498 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1498
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1498
      37 37 28 28 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1498
        1813 1498 0 0 37 28 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 28 37
        103 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2507 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1537 :
    rowColumnCheck integerGrams directData pair1813 1537 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1537
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1537
      37 37 29 29 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1537
        1813 1537 0 0 37 29 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 29 37
        99 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2508 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1575 :
    rowColumnCheck integerGrams directData pair1813 1575 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1575
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1575
      37 37 30 30 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1813.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1575
        1813 1575 0 0 37 30 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 30 37
        33 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2509 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1813_1612 :
    rowColumnCheck integerGrams directData pair1813 1612 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1612
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1612
      37 37 31 31 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1612
        1813 1612 0 0 37 31 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 31 37
        41 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2510 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1648 :
    rowColumnCheck integerGrams directData pair1813 1648 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1648
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1648
      37 37 32 32 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1648
        1813 1648 0 0 37 32 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 32 37
        169 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2511 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1683 :
    rowColumnCheck integerGrams directData pair1813 1683 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1683
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1683
      37 37 33 33 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1683
        1813 1683 0 0 37 33 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 33 37
        161 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2512 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
