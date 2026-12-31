/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First024/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First024/ColumnBatches/Batch000.coefficient_1332_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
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

theorem coefficient_1332_0000 :
    rowColumnCheck integerGrams directData pair1332 0 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0000
      24 24 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1332.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0000
        1332 0 0 0 24 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 0 24
        42 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1608 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1332_0067 :
    rowColumnCheck integerGrams directData pair1332 67 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0067
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0067
      24 24 1 1 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1332.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0067
        1332 67 0 0 24 1 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 1 24
        34 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1609 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1332_0133 :
    rowColumnCheck integerGrams directData pair1332 133 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0133
      24 24 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1332.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0133
        1332 133 0 0 24 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 2 2 24
        162 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1610 ordered_query0158
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1332_0198 :
    rowColumnCheck integerGrams directData pair1332 198 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0198
      24 24 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1332.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0198
        1332 198 0 0 24 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 3 3 24
        170 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1611 ordered_query0225
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1332_0262 :
    rowColumnCheck integerGrams directData pair1332 262 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0262
      24 24 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1332.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0262
        1332 262 0 0 24 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 4 4 24
        46 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1612 ordered_query0292
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1332_0325 :
    rowColumnCheck integerGrams directData pair1332 325 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0325
      24 24 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1332.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0325
        1332 325 0 0 24 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 5 24
        38 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1613 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1332_0387 :
    rowColumnCheck integerGrams directData pair1332 387 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0387
      24 24 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0387
        1332 387 0 0 24 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 6 6 24
        166 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1614 ordered_query0426
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_0448 :
    rowColumnCheck integerGrams directData pair1332 448 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0448
      24 24 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0448
        1332 448 0 0 24 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 7 7 24
        174 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1615 ordered_query0493
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_0508 :
    rowColumnCheck integerGrams directData pair1332 508 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0508
      24 24 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1332.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0508
        1332 508 0 0 24 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 8 8 24
        110 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1616 ordered_query0560
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1332_0567 :
    rowColumnCheck integerGrams directData pair1332 567 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0567
      24 24 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1332.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0567
        1332 567 0 0 24 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 9 9 24
        102 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1617 ordered_query0627
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1332_0625 :
    rowColumnCheck integerGrams directData pair1332 625 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0625
      24 24 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0625
        1332 625 0 0 24 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 10 10 24
        230 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1618 ordered_query0694
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_0682 :
    rowColumnCheck integerGrams directData pair1332 682 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0682
      24 24 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0682
        1332 682 0 0 24 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 11 11 24
        238 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1619 ordered_query0761
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_0738 :
    rowColumnCheck integerGrams directData pair1332 738 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0738
      24 24 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1332.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0738
        1332 738 0 0 24 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 12 12 24
        106 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1620 ordered_query0828
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1332_0793 :
    rowColumnCheck integerGrams directData pair1332 793 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0793
      24 24 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1332.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0793
        1332 793 0 0 24 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 13 24
        98 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1621 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1332_0847 :
    rowColumnCheck integerGrams directData pair1332 847 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0847
      24 24 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0847
        1332 847 0 0 24 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 14 14 24
        226 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1622 ordered_query0962
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_0900 :
    rowColumnCheck integerGrams directData pair1332 900 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0900
      24 24 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0900
        1332 900 0 0 24 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 15 15 24
        234 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1623 ordered_query1029
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_0952 :
    rowColumnCheck integerGrams directData pair1332 952 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair0952
      24 24 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1332.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair0952
        1332 952 0 0 24 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 16 24
        40 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1332_1003 :
    rowColumnCheck integerGrams directData pair1332 1003 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1003
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1003
      24 24 17 17 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1332.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1003
        1332 1003 0 0 24 17 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 17 24
        32 1 21 31 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1625 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0871 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1332_1053 :
    rowColumnCheck integerGrams directData pair1332 1053 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1053
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1053
      24 24 18 18 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1332.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1053
        1332 1053 0 0 24 18 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 18 18 24
        160 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1626 ordered_query1230
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1332_1102 :
    rowColumnCheck integerGrams directData pair1332 1102 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1102
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1102
      24 24 19 19 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1332.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1102
        1332 1102 0 0 24 19 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 19 19 24
        168 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1627 ordered_query1297
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1332_1150 :
    rowColumnCheck integerGrams directData pair1332 1150 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1150
      24 24 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1150
        1332 1150 0 0 24 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 20 20 24
        44 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1628 ordered_query1364
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_1197 :
    rowColumnCheck integerGrams directData pair1332 1197 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1197
      24 24 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1197
        1332 1197 0 0 24 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 21 21 24
        108 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1629 ordered_query1431
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_1243 :
    rowColumnCheck integerGrams directData pair1332 1243 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1243
      24 24 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query1332.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1243
        1332 1243 0 0 24 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 22 22 24
        104 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1630 ordered_query1498
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1332_1288 :
    rowColumnCheck integerGrams directData pair1332 1288 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1288
      24 24 23 23 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1332.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1288
        1332 1288 0 0 24 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 23 24
        8 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1631 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1332_1332 :
    rowColumnCheck integerGrams directData pair1332 1332 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1332
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1332
      24 24 24 24 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1332.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1332
        1332 1332 0 0 24 24 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 24 24
        0 0 24 24 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1632 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1332_1375 :
    rowColumnCheck integerGrams directData pair1332 1375 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1375
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1375
      24 24 25 25 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1332.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1375
        1332 1375 0 0 24 25 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1633 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 25 24
        128 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1633 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1332_1417 :
    rowColumnCheck integerGrams directData pair1332 1417 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1417
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1417
      24 24 26 26 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1332.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1417
        1332 1417 0 0 24 26 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 26 24
        136 1 25 35 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1634 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1332_1458 :
    rowColumnCheck integerGrams directData pair1332 1458 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1458
      24 24 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1332.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1458
        1332 1458 0 0 24 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 27 24
        12 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1635 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1332_1498 :
    rowColumnCheck integerGrams directData pair1332 1498 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1498
      24 24 28 28 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1332.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1498
        1332 1498 0 0 24 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 28 24
        76 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1636 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1332_1537 :
    rowColumnCheck integerGrams directData pair1332 1537 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1537
      24 24 29 29 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1332.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1537
        1332 1537 0 0 24 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 29 24
        72 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1637 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1332_1575 :
    rowColumnCheck integerGrams directData pair1332 1575 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1575
      24 24 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1332.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1575
        1332 1575 0 0 24 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 30 24
        10 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1332_1612 :
    rowColumnCheck integerGrams directData pair1332 1612 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1612
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1612
      24 24 31 31 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1332.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1612
        1332 1612 0 0 24 31 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 31 24
        2 1 21 31 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1639 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0871 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1332_1648 :
    rowColumnCheck integerGrams directData pair1332 1648 = true := by
  apply row_decoded_column integerGrams directData pair1332 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1332 pair1648
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1332 pair1648
      24 24 32 32 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1332.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1332 pair1648
        1332 1648 0 0 24 32 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1332 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 32 24
        130 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1640 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
