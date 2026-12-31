/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/ColumnBatches/Batch000.coefficient_0952_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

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

theorem coefficient_0952_0738 :
    rowColumnCheck integerGrams directData pair0952 738 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0738
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0738
      16 16 12 12 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0952.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0738
        952 738 0 0 16 12 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 12 16
        66 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1084 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0952_0793 :
    rowColumnCheck integerGrams directData pair0952 793 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0793
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0793
      16 16 13 13 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0793
        952 793 0 0 16 13 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 13 13 16
        74 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1085 ordered_query0887
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0952_0847 :
    rowColumnCheck integerGrams directData pair0952 847 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0847
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0847
      16 16 14 14 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0847
        952 847 0 0 16 14 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 14 14 16
        202 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1086 ordered_query0954
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0952_0900 :
    rowColumnCheck integerGrams directData pair0952 900 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0900
      16 16 15 15 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0952.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0900
        952 900 0 0 16 15 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 15 15 16
        194 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1087 ordered_query1021
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0952_0952 :
    rowColumnCheck integerGrams directData pair0952 952 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair0952
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair0952
      16 16 16 16 92080178665131936392628204690
      74977988030734309407371795310
      pair_query0952.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair0952
        952 952 0 0 16 16 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 16 16
        0 0 16 16 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query1088 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1088 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_0952_1003 :
    rowColumnCheck integerGrams directData pair0952 1003 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1003
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1003
      16 16 17 17 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0952.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1003
        952 1003 0 0 16 17 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 17 16
        8 1 4 14 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1089 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0174 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0952_1053 :
    rowColumnCheck integerGrams directData pair0952 1053 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1053
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1053
      16 16 18 18 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0952.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1053
        952 1053 0 0 16 18 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 18 16
        136 1 4 14 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1090 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0174 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0952_1102 :
    rowColumnCheck integerGrams directData pair0952 1102 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1102
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1102
      16 16 19 19 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0952.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1102
        952 1102 0 0 16 19 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 19 16
        128 1 4 14 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1091 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0174 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0952_1150 :
    rowColumnCheck integerGrams directData pair0952 1150 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1150
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1150
      16 16 20 20 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0952.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1150
        952 1150 0 0 16 20 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 20 16
        4 1 4 14 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1092 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0174 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0952_1197 :
    rowColumnCheck integerGrams directData pair0952 1197 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1197
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1197
      16 16 21 21 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0952.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1197
        952 1197 0 0 16 21 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 21 16
        68 1 4 14 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1093 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0174 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0952_1243 :
    rowColumnCheck integerGrams directData pair0952 1243 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1243
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1243
      16 16 22 22 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0952.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1243
        952 1243 0 0 16 22 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 22 16
        64 1 4 14 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1094 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0174 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0952_1288 :
    rowColumnCheck integerGrams directData pair0952 1288 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1288
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1288
      16 16 23 23 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0952.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1288
        952 1288 0 0 16 23 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 23 16
        32 1 30 20 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query1095 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0952_1332 :
    rowColumnCheck integerGrams directData pair0952 1332 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1332
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1332
      16 16 24 24 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0952.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1332
        952 1332 0 0 16 24 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 24 16
        40 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0952_1375 :
    rowColumnCheck integerGrams directData pair0952 1375 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1375
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1375
      16 16 25 25 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0952.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1375
        952 1375 0 0 16 25 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 25 16
        168 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1097 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0952_1417 :
    rowColumnCheck integerGrams directData pair0952 1417 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1417
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1417
      16 16 26 26 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0952.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1417
        952 1417 0 0 16 26 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 26 26 16
        160 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1098 ordered_query1758
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0952_1458 :
    rowColumnCheck integerGrams directData pair0952 1458 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1458
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1458
      16 16 27 27 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0952.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1458
        952 1458 0 0 16 27 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 27 16
        36 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0952_1498 :
    rowColumnCheck integerGrams directData pair0952 1498 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1498
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1498
      16 16 28 28 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0952.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1498
        952 1498 0 0 16 28 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 28 16
        100 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0952_1537 :
    rowColumnCheck integerGrams directData pair0952 1537 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1537
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1537
      16 16 29 29 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0952.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1537
        952 1537 0 0 16 29 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 29 16
        96 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1101 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0952_1575 :
    rowColumnCheck integerGrams directData pair0952 1575 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1575
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1575
      16 16 30 30 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0952.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1575
        952 1575 0 0 16 30 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 30 16
        34 1 20 30 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query1102 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0952_1612 :
    rowColumnCheck integerGrams directData pair0952 1612 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1612
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1612
      16 16 31 31 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0952.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1612
        952 1612 0 0 16 31 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 31 16
        42 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0952_1648 :
    rowColumnCheck integerGrams directData pair0952 1648 = true := by
  apply row_decoded_column integerGrams directData pair0952 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0952 pair1648
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0952 pair1648
      16 16 32 32 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0952.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0952 pair1648
        952 1648 0 0 16 32 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0952 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 32 16
        170 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
