/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/Columns01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1288_0738 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/Columns01.coefficient_1288_0738
   digest: Exact coefficient_1288_0738 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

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

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
