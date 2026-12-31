/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/Columns02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0508_1332 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/Columns02.coefficient_0508_1332
   digest: Exact coefficient_0508_1332 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_1332 :
    rowColumnCheck integerGrams directData pair0508 1332 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1332
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1332
      8 8 24 24 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1332
        508 1332 0 0 8 24 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 24 8
        110 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1375 :
    rowColumnCheck integerGrams directData pair0508 1375 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1375
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1375
      8 8 25 25 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1375
        508 1375 0 0 8 25 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 25 8
        238 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1417 :
    rowColumnCheck integerGrams directData pair0508 1417 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1417
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1417
      8 8 26 26 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1417
        508 1417 0 0 8 26 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 26 8
        230 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1458 :
    rowColumnCheck integerGrams directData pair0508 1458 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1458
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1458
      8 8 27 27 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1458
        508 1458 0 0 8 27 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 27 8
        98 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1498 :
    rowColumnCheck integerGrams directData pair0508 1498 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1498
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1498
      8 8 28 28 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1498
        508 1498 0 0 8 28 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 28 8
        34 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0564 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_1537 :
    rowColumnCheck integerGrams directData pair0508 1537 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1537
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1537
      8 8 29 29 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1537
        508 1537 0 0 8 29 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 29 8
        38 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1575 :
    rowColumnCheck integerGrams directData pair0508 1575 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1575
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1575
      8 8 30 30 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1575
        508 1575 0 0 8 30 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 30 8
        100 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_1612 :
    rowColumnCheck integerGrams directData pair0508 1612 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1612
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1612
      8 8 31 31 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1612
        508 1612 0 0 8 31 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 31 8
        108 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1648 :
    rowColumnCheck integerGrams directData pair0508 1648 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1648
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1648
      8 8 32 32 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1648
        508 1648 0 0 8 32 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 32 8
        236 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1683 :
    rowColumnCheck integerGrams directData pair0508 1683 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1683
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1683
      8 8 33 33 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1683
        508 1683 0 0 8 33 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 33 8
        228 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1717 :
    rowColumnCheck integerGrams directData pair0508 1717 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1717
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1717
      8 8 34 34 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1717
        508 1717 0 0 8 34 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 34 8
        96 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1750 :
    rowColumnCheck integerGrams directData pair0508 1750 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1750
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1750
      8 8 35 35 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1750
        508 1750 0 0 8 35 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 35 8
        32 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0571 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
