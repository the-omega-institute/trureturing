/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First026/ColumnBatches/Batch000.coefficient_1417_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1417_0000 :
    rowColumnCheck integerGrams directData pair1417 0 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0000
      26 26 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1417.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0000
        1417 0 0 0 26 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 0 0 26
        162 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1742 ordered_query0026
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1417_0067 :
    rowColumnCheck integerGrams directData pair1417 67 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0067
      26 26 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1417.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0067
        1417 67 0 0 26 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 1 1 26
        170 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1743 ordered_query0093
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1417_0133 :
    rowColumnCheck integerGrams directData pair1417 133 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0133
      26 26 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1417.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0133
        1417 133 0 0 26 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 2 2 26
        42 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1744 ordered_query0160
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1417_0198 :
    rowColumnCheck integerGrams directData pair1417 198 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0198
      26 26 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1417.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0198
        1417 198 0 0 26 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1745 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 3 26
        34 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1745 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1417_0262 :
    rowColumnCheck integerGrams directData pair1417 262 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0262
      26 26 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1417.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0262
        1417 262 0 0 26 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 4 4 26
        166 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1746 ordered_query0294
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1417_0325 :
    rowColumnCheck integerGrams directData pair1417 325 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0325
      26 26 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0325
        1417 325 0 0 26 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 5 5 26
        174 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1747 ordered_query0361
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_0387 :
    rowColumnCheck integerGrams directData pair1417 387 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0387
      26 26 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0387
        1417 387 0 0 26 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 6 6 26
        46 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1748 ordered_query0428
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_0448 :
    rowColumnCheck integerGrams directData pair1417 448 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0448
      26 26 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1417.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0448
        1417 448 0 0 26 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 7 26
        38 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1749 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1417_0508 :
    rowColumnCheck integerGrams directData pair1417 508 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0508
      26 26 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1417.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0508
        1417 508 0 0 26 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 8 8 26
        230 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1750 ordered_query0562
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1417_0567 :
    rowColumnCheck integerGrams directData pair1417 567 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0567
      26 26 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0567
        1417 567 0 0 26 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1751 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 9 9 26
        238 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1751 ordered_query0629
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_0625 :
    rowColumnCheck integerGrams directData pair1417 625 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0625
      26 26 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0625
        1417 625 0 0 26 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 10 10 26
        110 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1752 ordered_query0696
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_0682 :
    rowColumnCheck integerGrams directData pair1417 682 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0682
      26 26 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1417.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0682
        1417 682 0 0 26 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 11 26
        102 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1753 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1417_0738 :
    rowColumnCheck integerGrams directData pair1417 738 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0738
      26 26 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1417.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0738
        1417 738 0 0 26 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 12 12 26
        226 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1754 ordered_query0830
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1417_0793 :
    rowColumnCheck integerGrams directData pair1417 793 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0793
      26 26 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0793
        1417 793 0 0 26 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 13 13 26
        234 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1755 ordered_query0897
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_0847 :
    rowColumnCheck integerGrams directData pair1417 847 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0847
      26 26 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0847
        1417 847 0 0 26 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 14 14 26
        106 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1756 ordered_query0964
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_0900 :
    rowColumnCheck integerGrams directData pair1417 900 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0900
      26 26 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1417.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0900
        1417 900 0 0 26 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 15 26
        98 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1757 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1417_0952 :
    rowColumnCheck integerGrams directData pair1417 952 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair0952
      26 26 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1417.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair0952
        1417 952 0 0 26 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 16 16 26
        160 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1758 ordered_query1098
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1417_1003 :
    rowColumnCheck integerGrams directData pair1417 1003 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1003
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1003
      26 26 17 17 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1417.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1003
        1417 1003 0 0 26 17 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 17 26
        168 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1759 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1417_1053 :
    rowColumnCheck integerGrams directData pair1417 1053 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1053
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1053
      26 26 18 18 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1417.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1053
        1417 1053 0 0 26 18 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1760 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 18 26
        40 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1760 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1417_1102 :
    rowColumnCheck integerGrams directData pair1417 1102 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1102
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1102
      26 26 19 19 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1417.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1102
        1417 1102 0 0 26 19 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 19 26
        32 1 23 33 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1761 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0953 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1417_1150 :
    rowColumnCheck integerGrams directData pair1417 1150 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1150
      26 26 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1150
        1417 1150 0 0 26 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 20 20 26
        164 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1762 ordered_query1366
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_1197 :
    rowColumnCheck integerGrams directData pair1417 1197 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1197
      26 26 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1197
        1417 1197 0 0 26 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 21 21 26
        228 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1763 ordered_query1433
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_1243 :
    rowColumnCheck integerGrams directData pair1417 1243 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1243
      26 26 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query1417.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1243
        1417 1243 0 0 26 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1764 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 22 22 26
        224 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1764 ordered_query1500
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1417_1288 :
    rowColumnCheck integerGrams directData pair1417 1288 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1288
      26 26 23 23 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1417.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1288
        1417 1288 0 0 26 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 23 26
        128 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1765 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1417_1332 :
    rowColumnCheck integerGrams directData pair1417 1332 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1332
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1332
      26 26 24 24 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1417.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1332
        1417 1332 0 0 26 24 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 24 26
        136 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1766 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1417_1375 :
    rowColumnCheck integerGrams directData pair1417 1375 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1375
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1375
      26 26 25 25 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1417.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1375
        1417 1375 0 0 26 25 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 25 26
        8 1 35 25 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1767 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1417_1417 :
    rowColumnCheck integerGrams directData pair1417 1417 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1417
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1417
      26 26 26 26 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1417.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1417
        1417 1417 0 0 26 26 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 26 26
        0 0 26 26 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1768 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1417_1458 :
    rowColumnCheck integerGrams directData pair1417 1458 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1458
      26 26 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1417.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1458
        1417 1458 0 0 26 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 27 26
        132 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1769 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1417_1498 :
    rowColumnCheck integerGrams directData pair1417 1498 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1498
      26 26 28 28 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1417.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1498
        1417 1498 0 0 26 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 28 26
        196 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1770 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1417_1537 :
    rowColumnCheck integerGrams directData pair1417 1537 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1537
      26 26 29 29 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1417.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1537
        1417 1537 0 0 26 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 29 26
        192 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1771 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1417_1575 :
    rowColumnCheck integerGrams directData pair1417 1575 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1575
      26 26 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1417.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1575
        1417 1575 0 0 26 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 30 30 26
        130 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1772 ordered_query2036
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1417_1612 :
    rowColumnCheck integerGrams directData pair1417 1612 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1612
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1612
      26 26 31 31 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1417.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1612
        1417 1612 0 0 26 31 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1773 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 31 26
        138 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1773 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1417_1648 :
    rowColumnCheck integerGrams directData pair1417 1648 = true := by
  apply row_decoded_column integerGrams directData pair1417 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1417 pair1648
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1417 pair1648
      26 26 32 32 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1417.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1417 pair1648
        1417 1648 0 0 26 32 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1417 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 32 26
        10 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1774 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
