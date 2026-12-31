/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/Columns02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1102_1332 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/Columns02.coefficient_1102_1332
   digest: Exact coefficient_1102_1332 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1102_1332 :
    rowColumnCheck integerGrams directData pair1102 1332 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1332
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1332
      19 19 24 24 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1102.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1332
        1102 1332 0 0 19 24 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 24 19
        168 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1102_1375 :
    rowColumnCheck integerGrams directData pair1102 1375 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1375
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1375
      19 19 25 25 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1102.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1375
        1102 1375 0 0 19 25 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 25 19
        40 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1298 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1102_1417 :
    rowColumnCheck integerGrams directData pair1102 1417 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1417
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1417
      19 19 26 26 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1102.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1417
        1102 1417 0 0 19 26 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 26 19
        32 1 33 23 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1299 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1102_1458 :
    rowColumnCheck integerGrams directData pair1102 1458 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1458
      19 19 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1458
        1102 1458 0 0 19 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 27 27 19
        164 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1300 ordered_query1828
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1498 :
    rowColumnCheck integerGrams directData pair1102 1498 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1498
      19 19 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1498
        1102 1498 0 0 19 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 28 28 19
        228 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1301 ordered_query1895
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1537 :
    rowColumnCheck integerGrams directData pair1102 1537 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1537
      19 19 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1537
        1102 1537 0 0 19 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 29 29 19
        224 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1302 ordered_query1962
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1575 :
    rowColumnCheck integerGrams directData pair1102 1575 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1575
      19 19 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1102.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1575
        1102 1575 0 0 19 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 30 30 19
        162 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1303 ordered_query2029
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1102_1612 :
    rowColumnCheck integerGrams directData pair1102 1612 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1612
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1612
      19 19 31 31 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1102.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1612
        1102 1612 0 0 19 31 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 31 19
        170 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1304 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1102_1648 :
    rowColumnCheck integerGrams directData pair1102 1648 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1648
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1648
      19 19 32 32 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1102.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1648
        1102 1648 0 0 19 32 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 32 19
        42 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1305 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1102_1683 :
    rowColumnCheck integerGrams directData pair1102 1683 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1683
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1683
      19 19 33 33 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1102.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1683
        1102 1683 0 0 19 33 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 33 19
        34 1 23 33 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1306 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0953 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1102_1717 :
    rowColumnCheck integerGrams directData pair1102 1717 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1717
      19 19 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1717
        1102 1717 0 0 19 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 34 34 19
        166 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1307 ordered_query2297
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1750 :
    rowColumnCheck integerGrams directData pair1102 1750 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1750
      19 19 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1750
        1102 1750 0 0 19 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 35 35 19
        230 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1308 ordered_query2364
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
