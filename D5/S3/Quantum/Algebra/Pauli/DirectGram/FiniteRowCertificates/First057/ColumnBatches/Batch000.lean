/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch000.coefficient_2223_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2223_0000 :
    rowColumnCheck integerGrams directData pair2223 0 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0000
      57 57 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query2223.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0000
        2223 0 0 0 57 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 0 57
        16 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_2223_0067 :
    rowColumnCheck integerGrams directData pair2223 67 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0067
      57 57 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0067
        2223 67 0 0 57 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 1 57
        24 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3820 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_0133 :
    rowColumnCheck integerGrams directData pair2223 133 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0133
      57 57 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0133
        2223 133 0 0 57 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 2 57
        152 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3821 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_0198 :
    rowColumnCheck integerGrams directData pair2223 198 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0198
      57 57 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0198
        2223 198 0 0 57 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 3 57
        144 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3822 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_0262 :
    rowColumnCheck integerGrams directData pair2223 262 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0262
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0262
      57 57 4 4 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0262
        2223 262 0 0 57 4 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 4 57
        20 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3823 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_0325 :
    rowColumnCheck integerGrams directData pair2223 325 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0325
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0325
      57 57 5 5 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0325
        2223 325 0 0 57 5 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 5 5 57
        28 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3824 ordered_query0392
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0387 :
    rowColumnCheck integerGrams directData pair2223 387 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0387
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0387
      57 57 6 6 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0387
        2223 387 0 0 57 6 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 6 57
        156 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3825 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0448 :
    rowColumnCheck integerGrams directData pair2223 448 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0448
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0448
      57 57 7 7 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0448
        2223 448 0 0 57 7 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 7 57
        148 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3826 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0508 :
    rowColumnCheck integerGrams directData pair2223 508 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0508
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0508
      57 57 8 8 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0508
        2223 508 0 0 57 8 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 8 57
        84 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3827 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_0567 :
    rowColumnCheck integerGrams directData pair2223 567 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0567
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0567
      57 57 9 9 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0567
        2223 567 0 0 57 9 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 9 9 57
        92 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3828 ordered_query0660
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0625 :
    rowColumnCheck integerGrams directData pair2223 625 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0625
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0625
      57 57 10 10 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0625
        2223 625 0 0 57 10 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 10 57
        220 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3829 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0682 :
    rowColumnCheck integerGrams directData pair2223 682 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0682
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0682
      57 57 11 11 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0682
        2223 682 0 0 57 11 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3830 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 11 57
        212 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3830 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0738 :
    rowColumnCheck integerGrams directData pair2223 738 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0738
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0738
      57 57 12 12 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0738
        2223 738 0 0 57 12 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3831 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 12 57
        80 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3831 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_0793 :
    rowColumnCheck integerGrams directData pair2223 793 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0793
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0793
      57 57 13 13 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0793
        2223 793 0 0 57 13 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 13 13 57
        88 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3832 ordered_query0928
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0847 :
    rowColumnCheck integerGrams directData pair2223 847 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0847
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0847
      57 57 14 14 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0847
        2223 847 0 0 57 14 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3833 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 14 57
        216 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3833 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0900 :
    rowColumnCheck integerGrams directData pair2223 900 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0900
      57 57 15 15 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0900
        2223 900 0 0 57 15 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 15 57
        208 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3834 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_0952 :
    rowColumnCheck integerGrams directData pair2223 952 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair0952
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair0952
      57 57 16 16 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair0952
        2223 952 0 0 57 16 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 16 57
        18 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3835 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_1003 :
    rowColumnCheck integerGrams directData pair2223 1003 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1003
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1003
      57 57 17 17 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1003
        2223 1003 0 0 57 17 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3836 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 17 17 57
        26 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3836 ordered_query1196
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1053 :
    rowColumnCheck integerGrams directData pair2223 1053 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1053
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1053
      57 57 18 18 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1053
        2223 1053 0 0 57 18 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 18 57
        154 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3837 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1102 :
    rowColumnCheck integerGrams directData pair2223 1102 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1102
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1102
      57 57 19 19 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1102
        2223 1102 0 0 57 19 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 19 57
        146 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3838 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1150 :
    rowColumnCheck integerGrams directData pair2223 1150 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1150
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1150
      57 57 20 20 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1150
        2223 1150 0 0 57 20 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 20 20 57
        22 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3839 ordered_query1397
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1197 :
    rowColumnCheck integerGrams directData pair2223 1197 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1197
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1197
      57 57 21 21 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1197
        2223 1197 0 0 57 21 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3840 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 21 57
        86 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3840 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1243 :
    rowColumnCheck integerGrams directData pair2223 1243 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1243
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1243
      57 57 22 22 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1243
        2223 1243 0 0 57 22 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 22 57
        82 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3841 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1288 :
    rowColumnCheck integerGrams directData pair2223 1288 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1288
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1288
      57 57 23 23 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1288
        2223 1288 0 0 57 23 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3842 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 23 57
        50 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3842 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_1332 :
    rowColumnCheck integerGrams directData pair2223 1332 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1332
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1332
      57 57 24 24 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1332
        2223 1332 0 0 57 24 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3843 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 24 57
        58 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3843 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1375 :
    rowColumnCheck integerGrams directData pair2223 1375 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1375
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1375
      57 57 25 25 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1375
        2223 1375 0 0 57 25 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3844 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 25 57
        186 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3844 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1417 :
    rowColumnCheck integerGrams directData pair2223 1417 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1417
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1417
      57 57 26 26 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1417
        2223 1417 0 0 57 26 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3845 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 26 57
        178 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3845 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1458 :
    rowColumnCheck integerGrams directData pair2223 1458 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1458
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1458
      57 57 27 27 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1458
        2223 1458 0 0 57 27 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3846 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 27 57
        54 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3846 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1498 :
    rowColumnCheck integerGrams directData pair2223 1498 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1498
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1498
      57 57 28 28 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1498
        2223 1498 0 0 57 28 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3847 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 28 57
        118 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3847 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1537 :
    rowColumnCheck integerGrams directData pair2223 1537 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1537
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1537
      57 57 29 29 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1537
        2223 1537 0 0 57 29 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3848 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 29 57
        114 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3848 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1575 :
    rowColumnCheck integerGrams directData pair2223 1575 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1575
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1575
      57 57 30 30 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2223.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1575
        2223 1575 0 0 57 30 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3849 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 30 57
        48 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3849 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2223_1612 :
    rowColumnCheck integerGrams directData pair2223 1612 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1612
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1612
      57 57 31 31 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1612
        2223 1612 0 0 57 31 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3850 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 31 31 57
        56 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3850 ordered_query2134
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1648 :
    rowColumnCheck integerGrams directData pair2223 1648 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1648
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1648
      57 57 32 32 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1648
        2223 1648 0 0 57 32 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3851 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 32 57
        184 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3851 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2223_1683 :
    rowColumnCheck integerGrams directData pair2223 1683 = true := by
  apply row_decoded_column integerGrams directData pair2223 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2223 pair1683
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2223 pair1683
      57 57 33 33 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2223.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2223 pair1683
        2223 1683 0 0 57 33 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2223 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3852 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 33 57
        176 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3852 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
