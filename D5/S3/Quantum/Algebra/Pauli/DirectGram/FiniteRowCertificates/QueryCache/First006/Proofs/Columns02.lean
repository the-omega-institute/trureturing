/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/Columns02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0387_1332 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/Columns02.coefficient_0387_1332
   digest: Exact coefficient_0387_1332 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0387_1332 :
    rowColumnCheck integerGrams directData pair0387 1332 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1332
      6 6 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1332
        387 1332 0 0 6 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 24 6
        166 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1375 :
    rowColumnCheck integerGrams directData pair0387 1375 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1375
      6 6 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1375
        387 1375 0 0 6 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 25 6
        38 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1417 :
    rowColumnCheck integerGrams directData pair0387 1417 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1417
      6 6 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1417
        387 1417 0 0 6 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 26 6
        46 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1458 :
    rowColumnCheck integerGrams directData pair0387 1458 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1458
      6 6 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1458
        387 1458 0 0 6 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 27 6
        170 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1498 :
    rowColumnCheck integerGrams directData pair0387 1498 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1498
      6 6 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1498
        387 1498 0 0 6 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 28 6
        234 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1537 :
    rowColumnCheck integerGrams directData pair0387 1537 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1537
      6 6 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1537
        387 1537 0 0 6 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 29 6
        238 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1575 :
    rowColumnCheck integerGrams directData pair0387 1575 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1575
      6 6 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1575
        387 1575 0 0 6 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 30 6
        172 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0432 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0387_1612 :
    rowColumnCheck integerGrams directData pair0387 1612 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1612
      6 6 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1612
        387 1612 0 0 6 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 31 6
        164 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1648 :
    rowColumnCheck integerGrams directData pair0387 1648 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1648
      6 6 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1648
        387 1648 0 0 6 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 32 6
        36 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1683 :
    rowColumnCheck integerGrams directData pair0387 1683 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1683
      6 6 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1683
        387 1683 0 0 6 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 33 6
        44 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1717 :
    rowColumnCheck integerGrams directData pair0387 1717 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1717
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1717
      6 6 34 34 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1717
        387 1717 0 0 6 34 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 34 6
        168 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1750 :
    rowColumnCheck integerGrams directData pair0387 1750 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1750
      6 6 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1750
        387 1750 0 0 6 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 35 6
        232 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
