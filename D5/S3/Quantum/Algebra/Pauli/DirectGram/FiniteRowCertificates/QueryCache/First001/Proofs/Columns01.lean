/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/Columns01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0067_0738 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/Columns01.coefficient_0067_0738
   digest: Exact coefficient_0067_0738 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0067_0738 :
    rowColumnCheck integerGrams directData pair0067 738 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0738
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0738
      1 1 12 12 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0067.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0738
        67 738 0 0 1 12 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 12 12 1
        72 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0079 ordered_query0805
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0067_0793 :
    rowColumnCheck integerGrams directData pair0067 793 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0793
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0793
      1 1 13 13 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0067.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0793
        67 793 0 0 1 13 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 13 13 1
        64 1 1 11 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0080 ordered_query0872
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0051 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0067_0847 :
    rowColumnCheck integerGrams directData pair0067 847 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0847
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0847
      1 1 14 14 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0067.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0847
        67 847 0 0 1 14 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 14 14 1
        192 2 9 18 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0081 ordered_query0939
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0270 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0067_0900 :
    rowColumnCheck integerGrams directData pair0067 900 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0900
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0900
      1 1 15 15 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0067.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0900
        67 900 0 0 1 15 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 15 15 1
        200 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0082 ordered_query1006
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0067_0952 :
    rowColumnCheck integerGrams directData pair0067 952 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair0952
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair0952
      1 1 16 16 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0067.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair0952
        67 952 0 0 1 16 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 16 16 1
        10 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0083 ordered_query1073
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0067_1003 :
    rowColumnCheck integerGrams directData pair0067 1003 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair1003
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair1003
      1 1 17 17 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0067.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair1003
        67 1003 0 0 1 17 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 17 17 1
        2 1 1 11 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0084 ordered_query1140
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0051 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0067_1053 :
    rowColumnCheck integerGrams directData pair0067 1053 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair1053
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair1053
      1 1 18 18 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0067.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair1053
        67 1053 0 0 1 18 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 18 18 1
        130 2 9 18 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0085 ordered_query1207
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0270 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0067_1102 :
    rowColumnCheck integerGrams directData pair0067 1102 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair1102
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair1102
      1 1 19 19 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0067.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair1102
        67 1102 0 0 1 19 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 19 19 1
        138 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0086 ordered_query1274
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0067_1150 :
    rowColumnCheck integerGrams directData pair0067 1150 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair1150
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair1150
      1 1 20 20 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0067.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair1150
        67 1150 0 0 1 20 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 20 20 1
        14 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0087 ordered_query1341
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0067_1197 :
    rowColumnCheck integerGrams directData pair0067 1197 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair1197
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair1197
      1 1 21 21 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0067.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair1197
        67 1197 0 0 1 21 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 21 21 1
        78 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0088 ordered_query1408
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0067_1243 :
    rowColumnCheck integerGrams directData pair0067 1243 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair1243
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair1243
      1 1 22 22 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0067.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair1243
        67 1243 0 0 1 22 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 22 22 1
        74 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0089 ordered_query1475
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0067_1288 :
    rowColumnCheck integerGrams directData pair0067 1288 = true := by
  apply row_decoded_column integerGrams directData pair0067 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0067 pair1288
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0067 pair1288
      1 1 23 23 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0067.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0067 pair1288
        67 1288 0 0 1 23 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0067 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 23 23 1
        42 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0090 ordered_query1542
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
