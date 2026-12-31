/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/Columns02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1648_1332 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/Columns02.coefficient_1648_1332
   digest: Exact coefficient_1648_1332 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1648_1332 :
    rowColumnCheck integerGrams directData pair1648 1332 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1332
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1332
      32 32 24 24 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1648.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1332
        1648 1332 0 0 32 24 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 24 32
        130 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2168 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1648_1375 :
    rowColumnCheck integerGrams directData pair1648 1375 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1375
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1375
      32 32 25 25 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1648.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1375
        1648 1375 0 0 32 25 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 25 32
        2 1 32 22 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2169 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1648_1417 :
    rowColumnCheck integerGrams directData pair1648 1417 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1417
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1417
      32 32 26 26 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1648.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1417
        1648 1417 0 0 32 26 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 26 32
        10 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2170 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1648_1458 :
    rowColumnCheck integerGrams directData pair1648 1458 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1458
      32 32 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1458
        1648 1458 0 0 32 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 27 32
        142 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2171 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_1498 :
    rowColumnCheck integerGrams directData pair1648 1498 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1498
      32 32 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1498
        1648 1498 0 0 32 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 28 32
        206 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2172 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_1537 :
    rowColumnCheck integerGrams directData pair1648 1537 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1537
      32 32 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1537
        1648 1537 0 0 32 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 29 32
        202 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2173 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_1575 :
    rowColumnCheck integerGrams directData pair1648 1575 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1575
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1575
      32 32 30 30 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1648.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1575
        1648 1575 0 0 32 30 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 30 32
        136 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2174 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1648_1612 :
    rowColumnCheck integerGrams directData pair1648 1612 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1612
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1612
      32 32 31 31 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1648.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1612
        1648 1612 0 0 32 31 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 31 32
        128 1 26 36 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2175 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1076 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1648_1648 :
    rowColumnCheck integerGrams directData pair1648 1648 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1648
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1648
      32 32 32 32 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1648.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1648
        1648 1648 0 0 32 32 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 32 32
        0 0 32 32 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query2176 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2176 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1648_1683 :
    rowColumnCheck integerGrams directData pair1648 1683 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1683
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1683
      32 32 33 33 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1648.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1683
        1648 1683 0 0 32 33 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 33 32
        8 1 26 36 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2177 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1076 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1648_1717 :
    rowColumnCheck integerGrams directData pair1648 1717 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1717
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1717
      32 32 34 34 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1717
        1648 1717 0 0 32 34 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 34 32
        140 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2178 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_1750 :
    rowColumnCheck integerGrams directData pair1648 1750 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1750
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1750
      32 32 35 35 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1750
        1648 1750 0 0 32 35 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 35 32
        204 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2179 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
