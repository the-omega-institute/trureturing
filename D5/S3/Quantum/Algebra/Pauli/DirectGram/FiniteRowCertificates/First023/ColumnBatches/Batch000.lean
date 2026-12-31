/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch000.coefficient_1288_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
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

theorem coefficient_1288_0000 :
    rowColumnCheck integerGrams directData pair1288 0 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0000
      23 23 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query1288.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0000
        1288 0 0 0 23 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 0 23
        34 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_1288_0067 :
    rowColumnCheck integerGrams directData pair1288 67 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0067
      23 23 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0067
        1288 67 0 0 23 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 1 23
        42 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1542 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_0133 :
    rowColumnCheck integerGrams directData pair1288 133 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0133
      23 23 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0133
        1288 133 0 0 23 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 2 23
        170 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1543 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_0198 :
    rowColumnCheck integerGrams directData pair1288 198 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0198
      23 23 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0198
        1288 198 0 0 23 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 3 23
        162 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1544 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_0262 :
    rowColumnCheck integerGrams directData pair1288 262 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0262
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0262
      23 23 4 4 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0262
        1288 262 0 0 23 4 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 4 23
        38 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1545 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_0325 :
    rowColumnCheck integerGrams directData pair1288 325 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0325
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0325
      23 23 5 5 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0325
        1288 325 0 0 23 5 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 5 5 23
        46 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1546 ordered_query0358
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0387 :
    rowColumnCheck integerGrams directData pair1288 387 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0387
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0387
      23 23 6 6 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0387
        1288 387 0 0 23 6 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 6 6 23
        174 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1547 ordered_query0425
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0448 :
    rowColumnCheck integerGrams directData pair1288 448 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0448
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0448
      23 23 7 7 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0448
        1288 448 0 0 23 7 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 7 7 23
        166 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1548 ordered_query0492
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0508 :
    rowColumnCheck integerGrams directData pair1288 508 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0508
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0508
      23 23 8 8 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0508
        1288 508 0 0 23 8 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 8 23
        102 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1549 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_0567 :
    rowColumnCheck integerGrams directData pair1288 567 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0567
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0567
      23 23 9 9 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0567
        1288 567 0 0 23 9 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 9 9 23
        110 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1550 ordered_query0626
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0625 :
    rowColumnCheck integerGrams directData pair1288 625 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0625
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0625
      23 23 10 10 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0625
        1288 625 0 0 23 10 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 10 10 23
        238 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1551 ordered_query0693
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0682 :
    rowColumnCheck integerGrams directData pair1288 682 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0682
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0682
      23 23 11 11 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0682
        1288 682 0 0 23 11 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 11 11 23
        230 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1552 ordered_query0760
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0738 :
    rowColumnCheck integerGrams directData pair1288 738 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0738
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0738
      23 23 12 12 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0738
        1288 738 0 0 23 12 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 12 23
        98 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1553 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_0793 :
    rowColumnCheck integerGrams directData pair1288 793 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0793
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0793
      23 23 13 13 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0793
        1288 793 0 0 23 13 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 13 13 23
        106 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1554 ordered_query0894
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0847 :
    rowColumnCheck integerGrams directData pair1288 847 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0847
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0847
      23 23 14 14 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0847
        1288 847 0 0 23 14 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 14 14 23
        234 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1555 ordered_query0961
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0900 :
    rowColumnCheck integerGrams directData pair1288 900 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0900
      23 23 15 15 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0900
        1288 900 0 0 23 15 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 15 15 23
        226 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1556 ordered_query1028
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_0952 :
    rowColumnCheck integerGrams directData pair1288 952 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair0952
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair0952
      23 23 16 16 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query1288.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair0952
        1288 952 0 0 23 16 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 16 23
        32 1 20 30 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_1288_1003 :
    rowColumnCheck integerGrams directData pair1288 1003 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1003
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1003
      23 23 17 17 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1003
        1288 1003 0 0 23 17 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 17 23
        40 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1053 :
    rowColumnCheck integerGrams directData pair1288 1053 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1053
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1053
      23 23 18 18 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1053
        1288 1053 0 0 23 18 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 18 23
        168 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1102 :
    rowColumnCheck integerGrams directData pair1288 1102 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1102
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1102
      23 23 19 19 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1102
        1288 1102 0 0 23 19 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 19 23
        160 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1150 :
    rowColumnCheck integerGrams directData pair1288 1150 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1150
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1150
      23 23 20 20 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1150
        1288 1150 0 0 23 20 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 20 23
        36 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1197 :
    rowColumnCheck integerGrams directData pair1288 1197 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1197
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1197
      23 23 21 21 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1197
        1288 1197 0 0 23 21 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 21 23
        100 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1243 :
    rowColumnCheck integerGrams directData pair1288 1243 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1243
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1243
      23 23 22 22 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1243
        1288 1243 0 0 23 22 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 22 23
        96 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1288 :
    rowColumnCheck integerGrams directData pair1288 1288 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1288
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1288
      23 23 23 23 92080178665131936392628204690
      74977988030734309407371795310
      pair_query1288.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1288
        1288 1288 0 0 23 23 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 23 23
        0 0 23 23 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query1564 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1564 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_1288_1332 :
    rowColumnCheck integerGrams directData pair1288 1332 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1332
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1332
      23 23 24 24 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1288.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1332
        1288 1332 0 0 23 24 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 24 23
        8 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1565 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1288_1375 :
    rowColumnCheck integerGrams directData pair1288 1375 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1375
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1375
      23 23 25 25 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1288.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1375
        1288 1375 0 0 23 25 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 25 23
        136 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1566 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1288_1417 :
    rowColumnCheck integerGrams directData pair1288 1417 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1417
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1417
      23 23 26 26 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1288.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1417
        1288 1417 0 0 23 26 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 26 23
        128 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1567 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1288_1458 :
    rowColumnCheck integerGrams directData pair1288 1458 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1458
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1458
      23 23 27 27 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1288.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1458
        1288 1458 0 0 23 27 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 27 23
        4 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1568 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1288_1498 :
    rowColumnCheck integerGrams directData pair1288 1498 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1498
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1498
      23 23 28 28 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1288.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1498
        1288 1498 0 0 23 28 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 28 23
        68 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1569 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1288_1537 :
    rowColumnCheck integerGrams directData pair1288 1537 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1537
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1537
      23 23 29 29 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1288.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1537
        1288 1537 0 0 23 29 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 29 23
        64 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1570 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1288_1575 :
    rowColumnCheck integerGrams directData pair1288 1575 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1575
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1575
      23 23 30 30 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query1288.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1575
        1288 1575 0 0 23 30 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 30 23
        2 1 20 30 40
        1 1 (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_1288_1612 :
    rowColumnCheck integerGrams directData pair1288 1612 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1612
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1612
      23 23 31 31 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1612
        1288 1612 0 0 23 31 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 31 23
        10 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1648 :
    rowColumnCheck integerGrams directData pair1288 1648 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1648
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1648
      23 23 32 32 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1648
        1288 1648 0 0 23 32 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 32 23
        138 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1683 :
    rowColumnCheck integerGrams directData pair1288 1683 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1683
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1683
      23 23 33 33 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1683
        1288 1683 0 0 23 33 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 33 23
        130 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
