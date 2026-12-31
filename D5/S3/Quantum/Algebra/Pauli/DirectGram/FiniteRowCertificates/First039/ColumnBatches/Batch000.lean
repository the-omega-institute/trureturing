/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch000.coefficient_1872_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Entries039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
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

theorem coefficient_1872_0000 :
    rowColumnCheck integerGrams directData pair1872 0 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0000
      39 39 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1872.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0000
        1872 0 0 0 39 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 0 39
        137 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2613 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1872_0067 :
    rowColumnCheck integerGrams directData pair1872 67 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0067
      39 39 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1872.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0067
        1872 67 0 0 39 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 1 39
        129 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2614 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1872_0133 :
    rowColumnCheck integerGrams directData pair1872 133 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0133
      39 39 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1872.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0133
        1872 133 0 0 39 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 2 39
        1 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2615 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1872_0198 :
    rowColumnCheck integerGrams directData pair1872 198 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0198
      39 39 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1872.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0198
        1872 198 0 0 39 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 3 3 39
        9 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2616 ordered_query0240
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1872_0262 :
    rowColumnCheck integerGrams directData pair1872 262 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0262
      39 39 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1872.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0262
        1872 262 0 0 39 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 4 39
        141 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2617 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1872_0325 :
    rowColumnCheck integerGrams directData pair1872 325 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0325
      39 39 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0325
        1872 325 0 0 39 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 5 5 39
        133 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2618 ordered_query0374
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_0387 :
    rowColumnCheck integerGrams directData pair1872 387 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0387
      39 39 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1872.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0387
        1872 387 0 0 39 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 6 39
        5 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2619 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1872_0448 :
    rowColumnCheck integerGrams directData pair1872 448 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0448
      39 39 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0448
        1872 448 0 0 39 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 7 7 39
        13 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2620 ordered_query0508
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_0508 :
    rowColumnCheck integerGrams directData pair1872 508 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0508
      39 39 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1872.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0508
        1872 508 0 0 39 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 8 39
        205 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2621 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1872_0567 :
    rowColumnCheck integerGrams directData pair1872 567 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0567
      39 39 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0567
        1872 567 0 0 39 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 9 39
        197 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2622 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_0625 :
    rowColumnCheck integerGrams directData pair1872 625 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0625
      39 39 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1872.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0625
        1872 625 0 0 39 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 10 39
        69 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2623 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1872_0682 :
    rowColumnCheck integerGrams directData pair1872 682 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0682
      39 39 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0682
        1872 682 0 0 39 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 11 11 39
        77 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2624 ordered_query0776
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_0738 :
    rowColumnCheck integerGrams directData pair1872 738 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0738
      39 39 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1872.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0738
        1872 738 0 0 39 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 12 39
        201 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2625 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1872_0793 :
    rowColumnCheck integerGrams directData pair1872 793 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0793
      39 39 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0793
        1872 793 0 0 39 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 13 39
        193 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2626 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_0847 :
    rowColumnCheck integerGrams directData pair1872 847 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0847
      39 39 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1872.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0847
        1872 847 0 0 39 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 14 39
        65 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2627 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1872_0900 :
    rowColumnCheck integerGrams directData pair1872 900 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0900
      39 39 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0900
        1872 900 0 0 39 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 15 15 39
        73 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2628 ordered_query1044
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_0952 :
    rowColumnCheck integerGrams directData pair1872 952 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair0952
      39 39 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1872.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair0952
        1872 952 0 0 39 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 16 16 39
        139 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2629 ordered_query1111
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1872_1003 :
    rowColumnCheck integerGrams directData pair1872 1003 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1003
      39 39 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1003
        1872 1003 0 0 39 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 17 17 39
        131 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2630 ordered_query1178
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_1053 :
    rowColumnCheck integerGrams directData pair1872 1053 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1053
      39 39 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1872.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1053
        1872 1053 0 0 39 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 18 39
        3 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2631 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1872_1102 :
    rowColumnCheck integerGrams directData pair1872 1102 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1102
      39 39 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1102
        1872 1102 0 0 39 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 19 19 39
        11 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2632 ordered_query1312
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_1150 :
    rowColumnCheck integerGrams directData pair1872 1150 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1150
      39 39 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1872.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1150
        1872 1150 0 0 39 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2633 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 20 20 39
        143 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2633 ordered_query1379
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1872_1197 :
    rowColumnCheck integerGrams directData pair1872 1197 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1197
      39 39 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1872.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1197
        1872 1197 0 0 39 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 21 21 39
        207 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2634 ordered_query1446
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1872_1243 :
    rowColumnCheck integerGrams directData pair1872 1243 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1243
      39 39 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1872.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1243
        1872 1243 0 0 39 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 22 22 39
        203 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2635 ordered_query1513
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1872_1288 :
    rowColumnCheck integerGrams directData pair1872 1288 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1288
      39 39 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1872.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1288
        1872 1288 0 0 39 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 23 23 39
        171 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2636 ordered_query1580
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1872_1332 :
    rowColumnCheck integerGrams directData pair1872 1332 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1332
      39 39 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1332
        1872 1332 0 0 39 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 24 24 39
        163 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2637 ordered_query1647
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_1375 :
    rowColumnCheck integerGrams directData pair1872 1375 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1375
      39 39 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1872.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1375
        1872 1375 0 0 39 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 25 39
        35 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2638 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1872_1417 :
    rowColumnCheck integerGrams directData pair1872 1417 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1417
      39 39 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1417
        1872 1417 0 0 39 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 26 26 39
        43 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2639 ordered_query1781
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_1458 :
    rowColumnCheck integerGrams directData pair1872 1458 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1458
      39 39 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1872.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1458
        1872 1458 0 0 39 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 27 27 39
        175 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2640 ordered_query1848
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1872_1498 :
    rowColumnCheck integerGrams directData pair1872 1498 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1498
      39 39 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1872.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1498
        1872 1498 0 0 39 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 28 28 39
        239 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2641 ordered_query1915
        mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1872_1537 :
    rowColumnCheck integerGrams directData pair1872 1537 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1537
      39 39 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1872.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1537
        1872 1537 0 0 39 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 29 29 39
        235 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2642 ordered_query1982
        mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1872_1575 :
    rowColumnCheck integerGrams directData pair1872 1575 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1575
      39 39 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1872.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1575
        1872 1575 0 0 39 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2643 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 30 30 39
        169 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2643 ordered_query2049
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1872_1612 :
    rowColumnCheck integerGrams directData pair1872 1612 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1612
      39 39 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1612
        1872 1612 0 0 39 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 31 31 39
        161 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2644 ordered_query2116
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1872_1648 :
    rowColumnCheck integerGrams directData pair1872 1648 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1648
      39 39 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1872.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1648
        1872 1648 0 0 39 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 32 32 39
        33 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2645 ordered_query2183
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1872_1683 :
    rowColumnCheck integerGrams directData pair1872 1683 = true := by
  apply row_decoded_column integerGrams directData pair1872 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1872 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1872 pair1683
      39 39 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query1872.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1872 pair1683
        1872 1683 0 0 39 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1872 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 33 33 39
        41 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2646 ordered_query2250
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
