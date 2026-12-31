/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First025/ColumnBatches/Batch000.coefficient_1375_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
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

theorem coefficient_1375_0000 :
    rowColumnCheck integerGrams directData pair1375 0 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0000
      25 25 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1375.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0000
        1375 0 0 0 25 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 0 25
        170 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1675 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1375_0067 :
    rowColumnCheck integerGrams directData pair1375 67 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0067
      25 25 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1375.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0067
        1375 67 0 0 25 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 1 1 25
        162 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1676 ordered_query0092
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1375_0133 :
    rowColumnCheck integerGrams directData pair1375 133 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0133
      25 25 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1375.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0133
        1375 133 0 0 25 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 2 25
        34 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1677 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1375_0198 :
    rowColumnCheck integerGrams directData pair1375 198 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0198
      25 25 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1375.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0198
        1375 198 0 0 25 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 3 3 25
        42 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1678 ordered_query0226
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1375_0262 :
    rowColumnCheck integerGrams directData pair1375 262 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0262
      25 25 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1375.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0262
        1375 262 0 0 25 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 4 25
        174 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1679 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1375_0325 :
    rowColumnCheck integerGrams directData pair1375 325 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0325
      25 25 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0325
        1375 325 0 0 25 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 5 5 25
        166 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1680 ordered_query0360
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_0387 :
    rowColumnCheck integerGrams directData pair1375 387 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0387
      25 25 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1375.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0387
        1375 387 0 0 25 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 6 25
        38 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1681 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1375_0448 :
    rowColumnCheck integerGrams directData pair1375 448 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0448
      25 25 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0448
        1375 448 0 0 25 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 7 7 25
        46 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1682 ordered_query0494
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_0508 :
    rowColumnCheck integerGrams directData pair1375 508 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0508
      25 25 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1375.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0508
        1375 508 0 0 25 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 8 8 25
        238 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1683 ordered_query0561
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1375_0567 :
    rowColumnCheck integerGrams directData pair1375 567 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0567
      25 25 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0567
        1375 567 0 0 25 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 9 9 25
        230 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1684 ordered_query0628
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_0625 :
    rowColumnCheck integerGrams directData pair1375 625 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0625
      25 25 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1375.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0625
        1375 625 0 0 25 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 10 10 25
        102 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1685 ordered_query0695
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1375_0682 :
    rowColumnCheck integerGrams directData pair1375 682 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0682
      25 25 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0682
        1375 682 0 0 25 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 11 11 25
        110 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1686 ordered_query0762
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_0738 :
    rowColumnCheck integerGrams directData pair1375 738 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0738
      25 25 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1375.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0738
        1375 738 0 0 25 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 12 12 25
        234 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1687 ordered_query0829
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1375_0793 :
    rowColumnCheck integerGrams directData pair1375 793 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0793
      25 25 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0793
        1375 793 0 0 25 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 13 13 25
        226 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1688 ordered_query0896
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_0847 :
    rowColumnCheck integerGrams directData pair1375 847 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0847
      25 25 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1375.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0847
        1375 847 0 0 25 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 14 14 25
        98 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1689 ordered_query0963
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1375_0900 :
    rowColumnCheck integerGrams directData pair1375 900 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0900
      25 25 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0900
        1375 900 0 0 25 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 15 15 25
        106 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1690 ordered_query1030
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_0952 :
    rowColumnCheck integerGrams directData pair1375 952 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair0952
      25 25 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1375.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair0952
        1375 952 0 0 25 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 16 16 25
        168 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1691 ordered_query1097
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1375_1003 :
    rowColumnCheck integerGrams directData pair1375 1003 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1003
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1003
      25 25 17 17 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1375.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1003
        1375 1003 0 0 25 17 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 17 17 25
        160 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1692 ordered_query1164
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1375_1053 :
    rowColumnCheck integerGrams directData pair1375 1053 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1053
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1053
      25 25 18 18 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1375.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1053
        1375 1053 0 0 25 18 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1693 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 18 25
        32 1 22 32 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1693 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1375_1102 :
    rowColumnCheck integerGrams directData pair1375 1102 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1102
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1102
      25 25 19 19 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1375.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1102
        1375 1102 0 0 25 19 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 19 19 25
        40 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1694 ordered_query1298
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1375_1150 :
    rowColumnCheck integerGrams directData pair1375 1150 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1150
      25 25 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1150
        1375 1150 0 0 25 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 20 20 25
        172 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1695 ordered_query1365
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_1197 :
    rowColumnCheck integerGrams directData pair1375 1197 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1197
      25 25 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1197
        1375 1197 0 0 25 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 21 21 25
        236 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1696 ordered_query1432
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_1243 :
    rowColumnCheck integerGrams directData pair1375 1243 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1243
      25 25 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query1375.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1243
        1375 1243 0 0 25 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 22 22 25
        232 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1697 ordered_query1499
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1375_1288 :
    rowColumnCheck integerGrams directData pair1375 1288 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1288
      25 25 23 23 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1375.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1288
        1375 1288 0 0 25 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 23 25
        136 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1698 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1375_1332 :
    rowColumnCheck integerGrams directData pair1375 1332 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1332
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1332
      25 25 24 24 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1375.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1332
        1375 1332 0 0 25 24 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 24 25
        128 1 25 35 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1699 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1375_1375 :
    rowColumnCheck integerGrams directData pair1375 1375 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1375
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1375
      25 25 25 25 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1375.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1375
        1375 1375 0 0 25 25 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 25 25
        0 0 25 25 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1700 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1375_1417 :
    rowColumnCheck integerGrams directData pair1375 1417 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1417
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1417
      25 25 26 26 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1375.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1417
        1375 1417 0 0 25 26 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 26 25
        8 1 25 35 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1701 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1375_1458 :
    rowColumnCheck integerGrams directData pair1375 1458 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1458
      25 25 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1375.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1458
        1375 1458 0 0 25 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 27 25
        140 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1702 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1375_1498 :
    rowColumnCheck integerGrams directData pair1375 1498 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1498
      25 25 28 28 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1375.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1498
        1375 1498 0 0 25 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 28 25
        204 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1703 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1375_1537 :
    rowColumnCheck integerGrams directData pair1375 1537 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1537
      25 25 29 29 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1375.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1537
        1375 1537 0 0 25 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 29 25
        200 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1704 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1375_1575 :
    rowColumnCheck integerGrams directData pair1375 1575 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1575
      25 25 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1375.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1575
        1375 1575 0 0 25 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 30 30 25
        138 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1705 ordered_query2035
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1375_1612 :
    rowColumnCheck integerGrams directData pair1375 1612 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1612
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1612
      25 25 31 31 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1375.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1612
        1375 1612 0 0 25 31 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 31 31 25
        130 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1706 ordered_query2102
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1375_1648 :
    rowColumnCheck integerGrams directData pair1375 1648 = true := by
  apply row_decoded_column integerGrams directData pair1375 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1375 pair1648
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1375 pair1648
      25 25 32 32 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1375.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1375 pair1648
        1375 1648 0 0 25 32 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1375 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 32 25
        2 1 22 32 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1707 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
