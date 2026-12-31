/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch000.coefficient_2068_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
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

theorem coefficient_2068_0738 :
    rowColumnCheck integerGrams directData pair2068 738 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0738
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0738
      47 47 12 12 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0738
        2068 738 0 0 47 12 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 12 47
        81 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3161 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_0793 :
    rowColumnCheck integerGrams directData pair2068 793 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0793
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0793
      47 47 13 13 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0793
        2068 793 0 0 47 13 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 13 13 47
        89 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3162 ordered_query0918
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_0847 :
    rowColumnCheck integerGrams directData pair2068 847 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0847
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0847
      47 47 14 14 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0847
        2068 847 0 0 47 14 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 14 47
        217 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3163 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_0900 :
    rowColumnCheck integerGrams directData pair2068 900 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0900
      47 47 15 15 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0900
        2068 900 0 0 47 15 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 15 15 47
        209 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3164 ordered_query1052
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_0952 :
    rowColumnCheck integerGrams directData pair2068 952 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair0952
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair0952
      47 47 16 16 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair0952
        2068 952 0 0 47 16 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 16 47
        19 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3165 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_1003 :
    rowColumnCheck integerGrams directData pair2068 1003 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1003
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1003
      47 47 17 17 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1003
        2068 1003 0 0 47 17 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 17 17 47
        27 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3166 ordered_query1186
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1053 :
    rowColumnCheck integerGrams directData pair2068 1053 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1053
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1053
      47 47 18 18 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1053
        2068 1053 0 0 47 18 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 18 18 47
        155 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3167 ordered_query1253
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1102 :
    rowColumnCheck integerGrams directData pair2068 1102 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1102
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1102
      47 47 19 19 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1102
        2068 1102 0 0 47 19 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 19 19 47
        147 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3168 ordered_query1320
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1150 :
    rowColumnCheck integerGrams directData pair2068 1150 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1150
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1150
      47 47 20 20 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1150
        2068 1150 0 0 47 20 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 20 47
        23 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3169 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1197 :
    rowColumnCheck integerGrams directData pair2068 1197 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1197
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1197
      47 47 21 21 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1197
        2068 1197 0 0 47 21 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 21 47
        87 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3170 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1243 :
    rowColumnCheck integerGrams directData pair2068 1243 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1243
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1243
      47 47 22 22 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1243
        2068 1243 0 0 47 22 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 22 47
        83 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3171 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1288 :
    rowColumnCheck integerGrams directData pair2068 1288 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1288
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1288
      47 47 23 23 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1288
        2068 1288 0 0 47 23 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 23 47
        51 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3172 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_1332 :
    rowColumnCheck integerGrams directData pair2068 1332 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1332
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1332
      47 47 24 24 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1332
        2068 1332 0 0 47 24 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 24 47
        59 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3173 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1375 :
    rowColumnCheck integerGrams directData pair2068 1375 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1375
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1375
      47 47 25 25 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1375
        2068 1375 0 0 47 25 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 25 47
        187 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3174 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1417 :
    rowColumnCheck integerGrams directData pair2068 1417 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1417
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1417
      47 47 26 26 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1417
        2068 1417 0 0 47 26 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 26 47
        179 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3175 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1458 :
    rowColumnCheck integerGrams directData pair2068 1458 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1458
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1458
      47 47 27 27 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1458
        2068 1458 0 0 47 27 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 27 47
        55 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3176 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1498 :
    rowColumnCheck integerGrams directData pair2068 1498 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1498
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1498
      47 47 28 28 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1498
        2068 1498 0 0 47 28 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 28 47
        119 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3177 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1537 :
    rowColumnCheck integerGrams directData pair2068 1537 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1537
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1537
      47 47 29 29 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1537
        2068 1537 0 0 47 29 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 29 47
        115 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3178 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1575 :
    rowColumnCheck integerGrams directData pair2068 1575 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1575
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1575
      47 47 30 30 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query2068.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1575
        2068 1575 0 0 47 30 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 30 47
        49 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query3179 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_2068_1612 :
    rowColumnCheck integerGrams directData pair2068 1612 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1612
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1612
      47 47 31 31 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1612
        2068 1612 0 0 47 31 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 31 31 47
        57 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3180 ordered_query2124
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1648 :
    rowColumnCheck integerGrams directData pair2068 1648 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1648
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1648
      47 47 32 32 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1648
        2068 1648 0 0 47 32 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 32 47
        185 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3181 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2068_1683 :
    rowColumnCheck integerGrams directData pair2068 1683 = true := by
  apply row_decoded_column integerGrams directData pair2068 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2068 pair1683
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2068 pair1683
      47 47 33 33 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2068.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2068 pair1683
        2068 1683 0 0 47 33 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2068 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 33 47
        177 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3182 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
