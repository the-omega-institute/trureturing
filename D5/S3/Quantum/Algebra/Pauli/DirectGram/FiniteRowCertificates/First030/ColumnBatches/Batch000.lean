/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch000.coefficient_1575_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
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

theorem coefficient_1575_0000 :
    rowColumnCheck integerGrams directData pair1575 0 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0000
      30 30 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query1575.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0000
        1575 0 0 0 30 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 0 30
        32 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_1575_0067 :
    rowColumnCheck integerGrams directData pair1575 67 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0067
      30 30 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1575.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0067
        1575 67 0 0 30 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 1 30
        40 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2011 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1575_0133 :
    rowColumnCheck integerGrams directData pair1575 133 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0133
      30 30 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1575.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0133
        1575 133 0 0 30 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 2 30
        168 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2012 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1575_0198 :
    rowColumnCheck integerGrams directData pair1575 198 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0198
      30 30 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1575.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0198
        1575 198 0 0 30 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 3 3 30
        160 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2013 ordered_query0231
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1575_0262 :
    rowColumnCheck integerGrams directData pair1575 262 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0262
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0262
      30 30 4 4 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1575.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0262
        1575 262 0 0 30 4 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 4 30
        36 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2014 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1575_0325 :
    rowColumnCheck integerGrams directData pair1575 325 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0325
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0325
      30 30 5 5 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0325
        1575 325 0 0 30 5 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 5 5 30
        44 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2015 ordered_query0365
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0387 :
    rowColumnCheck integerGrams directData pair1575 387 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0387
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0387
      30 30 6 6 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0387
        1575 387 0 0 30 6 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 6 6 30
        172 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2016 ordered_query0432
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0448 :
    rowColumnCheck integerGrams directData pair1575 448 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0448
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0448
      30 30 7 7 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0448
        1575 448 0 0 30 7 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 7 7 30
        164 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2017 ordered_query0499
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0508 :
    rowColumnCheck integerGrams directData pair1575 508 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0508
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0508
      30 30 8 8 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1575.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0508
        1575 508 0 0 30 8 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 8 30
        100 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2018 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1575_0567 :
    rowColumnCheck integerGrams directData pair1575 567 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0567
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0567
      30 30 9 9 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0567
        1575 567 0 0 30 9 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 9 9 30
        108 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2019 ordered_query0633
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0625 :
    rowColumnCheck integerGrams directData pair1575 625 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0625
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0625
      30 30 10 10 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0625
        1575 625 0 0 30 10 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 10 10 30
        236 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2020 ordered_query0700
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0682 :
    rowColumnCheck integerGrams directData pair1575 682 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0682
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0682
      30 30 11 11 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0682
        1575 682 0 0 30 11 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 11 11 30
        228 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2021 ordered_query0767
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0738 :
    rowColumnCheck integerGrams directData pair1575 738 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0738
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0738
      30 30 12 12 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1575.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0738
        1575 738 0 0 30 12 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 12 30
        96 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query2022 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1575_0793 :
    rowColumnCheck integerGrams directData pair1575 793 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0793
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0793
      30 30 13 13 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0793
        1575 793 0 0 30 13 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 13 13 30
        104 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2023 ordered_query0901
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0847 :
    rowColumnCheck integerGrams directData pair1575 847 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0847
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0847
      30 30 14 14 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0847
        1575 847 0 0 30 14 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 14 30
        232 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2024 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0900 :
    rowColumnCheck integerGrams directData pair1575 900 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0900
      30 30 15 15 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1575.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0900
        1575 900 0 0 30 15 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 15 15 30
        224 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2025 ordered_query1035
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1575_0952 :
    rowColumnCheck integerGrams directData pair1575 952 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair0952
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair0952
      30 30 16 16 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query1575.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair0952
        1575 952 0 0 30 16 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 16 30
        34 1 30 20 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query2026 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_1575_1003 :
    rowColumnCheck integerGrams directData pair1575 1003 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1003
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1003
      30 30 17 17 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1003
        1575 1003 0 0 30 17 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 17 17 30
        42 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2027 ordered_query1169
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1053 :
    rowColumnCheck integerGrams directData pair1575 1053 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1053
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1053
      30 30 18 18 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1053
        1575 1053 0 0 30 18 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 18 30
        170 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2028 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1102 :
    rowColumnCheck integerGrams directData pair1575 1102 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1102
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1102
      30 30 19 19 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1102
        1575 1102 0 0 30 19 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 19 19 30
        162 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2029 ordered_query1303
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1150 :
    rowColumnCheck integerGrams directData pair1575 1150 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1150
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1150
      30 30 20 20 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1150
        1575 1150 0 0 30 20 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 20 30
        38 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1197 :
    rowColumnCheck integerGrams directData pair1575 1197 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1197
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1197
      30 30 21 21 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1197
        1575 1197 0 0 30 21 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 21 30
        102 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1243 :
    rowColumnCheck integerGrams directData pair1575 1243 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1243
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1243
      30 30 22 22 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1243
        1575 1243 0 0 30 22 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 22 30
        98 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1288 :
    rowColumnCheck integerGrams directData pair1575 1288 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1288
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1288
      30 30 23 23 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query1575.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1288
        1575 1288 0 0 30 23 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 23 30
        2 1 30 20 40
        1 1 (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query2033 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_1575_1332 :
    rowColumnCheck integerGrams directData pair1575 1332 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1332
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1332
      30 30 24 24 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1332
        1575 1332 0 0 30 24 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 24 30
        10 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1375 :
    rowColumnCheck integerGrams directData pair1575 1375 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1375
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1375
      30 30 25 25 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1375
        1575 1375 0 0 30 25 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 25 30
        138 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1417 :
    rowColumnCheck integerGrams directData pair1575 1417 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1417
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1417
      30 30 26 26 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1417
        1575 1417 0 0 30 26 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 26 30
        130 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1458 :
    rowColumnCheck integerGrams directData pair1575 1458 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1458
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1458
      30 30 27 27 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1458
        1575 1458 0 0 30 27 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 27 30
        6 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1498 :
    rowColumnCheck integerGrams directData pair1575 1498 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1498
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1498
      30 30 28 28 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1498
        1575 1498 0 0 30 28 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 28 30
        70 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1537 :
    rowColumnCheck integerGrams directData pair1575 1537 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1537
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1537
      30 30 29 29 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1575.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1537
        1575 1537 0 0 30 29 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 29 30
        66 2 24 21 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2039 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1575_1575 :
    rowColumnCheck integerGrams directData pair1575 1575 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1575
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1575
      30 30 30 30 92080178665131936392628204690
      74977988030734309407371795310
      pair_query1575.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1575
        1575 1575 0 0 30 30 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 30 30
        0 0 30 30 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query2040 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2040 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_1575_1612 :
    rowColumnCheck integerGrams directData pair1575 1612 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1612
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1612
      30 30 31 31 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1575.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1612
        1575 1612 0 0 30 31 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 31 30
        8 1 6 16 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2041 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0256 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1575_1648 :
    rowColumnCheck integerGrams directData pair1575 1648 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1648
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1648
      30 30 32 32 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1575.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1648
        1575 1648 0 0 30 32 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 32 30
        136 1 6 16 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2042 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0256 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1575_1683 :
    rowColumnCheck integerGrams directData pair1575 1683 = true := by
  apply row_decoded_column integerGrams directData pair1575 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1575 pair1683
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1575 pair1683
      30 30 33 33 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1575.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1575 pair1683
        1575 1683 0 0 30 33 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1575 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 33 30
        128 1 6 16 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2043 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0256 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
