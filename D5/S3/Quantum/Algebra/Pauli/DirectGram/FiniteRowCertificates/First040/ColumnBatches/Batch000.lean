/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch000.coefficient_1900_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1900_0000 :
    rowColumnCheck integerGrams directData pair1900 0 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0000
      40 40 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1900.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0000
        1900 0 0 0 40 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 0 40
        129 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2680 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1900_0067 :
    rowColumnCheck integerGrams directData pair1900 67 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0067
      40 40 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1900.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0067
        1900 67 0 0 40 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 1 40
        137 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1900_0133 :
    rowColumnCheck integerGrams directData pair1900 133 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0133
      40 40 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1900.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0133
        1900 133 0 0 40 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 2 2 40
        9 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2682 ordered_query0174
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1900_0198 :
    rowColumnCheck integerGrams directData pair1900 198 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0198
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0198
      40 40 3 3 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1900.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0198
        1900 198 0 0 40 3 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 3 40
        1 1 13 3 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2683 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0523 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1900_0262 :
    rowColumnCheck integerGrams directData pair1900 262 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0262
      40 40 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1900.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0262
        1900 262 0 0 40 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 4 4 40
        133 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2684 ordered_query0308
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1900_0325 :
    rowColumnCheck integerGrams directData pair1900 325 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0325
      40 40 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0325
        1900 325 0 0 40 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 5 5 40
        141 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2685 ordered_query0375
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0387 :
    rowColumnCheck integerGrams directData pair1900 387 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0387
      40 40 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0387
        1900 387 0 0 40 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 6 6 40
        13 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2686 ordered_query0442
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0448 :
    rowColumnCheck integerGrams directData pair1900 448 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0448
      40 40 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0448
        1900 448 0 0 40 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 7 7 40
        5 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2687 ordered_query0509
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_0508 :
    rowColumnCheck integerGrams directData pair1900 508 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0508
      40 40 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1900.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0508
        1900 508 0 0 40 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 8 8 40
        197 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2688 ordered_query0576
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1900_0567 :
    rowColumnCheck integerGrams directData pair1900 567 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0567
      40 40 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0567
        1900 567 0 0 40 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 9 9 40
        205 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2689 ordered_query0643
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0625 :
    rowColumnCheck integerGrams directData pair1900 625 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0625
      40 40 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0625
        1900 625 0 0 40 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 10 10 40
        77 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2690 ordered_query0710
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0682 :
    rowColumnCheck integerGrams directData pair1900 682 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0682
      40 40 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0682
        1900 682 0 0 40 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 11 40
        69 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2691 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_0738 :
    rowColumnCheck integerGrams directData pair1900 738 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0738
      40 40 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1900.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0738
        1900 738 0 0 40 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 12 12 40
        193 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2692 ordered_query0844
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1900_0793 :
    rowColumnCheck integerGrams directData pair1900 793 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0793
      40 40 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0793
        1900 793 0 0 40 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2693 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 13 13 40
        201 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2693 ordered_query0911
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0847 :
    rowColumnCheck integerGrams directData pair1900 847 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0847
      40 40 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0847
        1900 847 0 0 40 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 14 14 40
        73 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2694 ordered_query0978
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_0900 :
    rowColumnCheck integerGrams directData pair1900 900 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0900
      40 40 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0900
        1900 900 0 0 40 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 15 15 40
        65 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2695 ordered_query1045
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_0952 :
    rowColumnCheck integerGrams directData pair1900 952 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair0952
      40 40 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1900.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair0952
        1900 952 0 0 40 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 16 16 40
        131 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2696 ordered_query1112
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1900_1003 :
    rowColumnCheck integerGrams directData pair1900 1003 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1003
      40 40 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1003
        1900 1003 0 0 40 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 17 17 40
        139 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2697 ordered_query1179
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_1053 :
    rowColumnCheck integerGrams directData pair1900 1053 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1053
      40 40 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1053
        1900 1053 0 0 40 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 18 18 40
        11 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2698 ordered_query1246
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_1102 :
    rowColumnCheck integerGrams directData pair1900 1102 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1102
      40 40 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1102
        1900 1102 0 0 40 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 19 19 40
        3 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2699 ordered_query1313
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_1150 :
    rowColumnCheck integerGrams directData pair1900 1150 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1150
      40 40 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1900.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1150
        1900 1150 0 0 40 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 20 20 40
        135 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2700 ordered_query1380
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1900_1197 :
    rowColumnCheck integerGrams directData pair1900 1197 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1197
      40 40 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1900.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1197
        1900 1197 0 0 40 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 21 21 40
        199 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2701 ordered_query1447
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1900_1243 :
    rowColumnCheck integerGrams directData pair1900 1243 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1243
      40 40 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1900.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1243
        1900 1243 0 0 40 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 22 22 40
        195 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2702 ordered_query1514
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1900_1288 :
    rowColumnCheck integerGrams directData pair1900 1288 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1288
      40 40 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1900.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1288
        1900 1288 0 0 40 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 23 23 40
        163 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2703 ordered_query1581
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1900_1332 :
    rowColumnCheck integerGrams directData pair1900 1332 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1332
      40 40 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1332
        1900 1332 0 0 40 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 24 24 40
        171 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2704 ordered_query1648
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_1375 :
    rowColumnCheck integerGrams directData pair1900 1375 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1375
      40 40 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1375
        1900 1375 0 0 40 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 25 25 40
        43 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2705 ordered_query1715
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_1417 :
    rowColumnCheck integerGrams directData pair1900 1417 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1417
      40 40 26 26 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1417
        1900 1417 0 0 40 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 26 26 40
        35 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2706 ordered_query1782
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_1458 :
    rowColumnCheck integerGrams directData pair1900 1458 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1458
      40 40 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1900.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1458
        1900 1458 0 0 40 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 27 27 40
        167 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2707 ordered_query1849
        mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1900_1498 :
    rowColumnCheck integerGrams directData pair1900 1498 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1498
      40 40 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1900.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1498
        1900 1498 0 0 40 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 28 28 40
        231 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2708 ordered_query1916
        mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1900_1537 :
    rowColumnCheck integerGrams directData pair1900 1537 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1537
      40 40 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1900.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1537
        1900 1537 0 0 40 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 29 29 40
        227 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2709 ordered_query1983
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1900_1575 :
    rowColumnCheck integerGrams directData pair1900 1575 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1575
      40 40 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1900.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1575
        1900 1575 0 0 40 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 30 30 40
        161 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2710 ordered_query2050
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1900_1612 :
    rowColumnCheck integerGrams directData pair1900 1612 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1612
      40 40 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1612
        1900 1612 0 0 40 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 31 31 40
        169 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2711 ordered_query2117
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_1648 :
    rowColumnCheck integerGrams directData pair1900 1648 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1648
      40 40 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1900.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1648
        1900 1648 0 0 40 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 32 32 40
        41 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2712 ordered_query2184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1900_1683 :
    rowColumnCheck integerGrams directData pair1900 1683 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1683
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1683
      40 40 33 33 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1683
        1900 1683 0 0 40 33 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 33 33 40
        33 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2713 ordered_query2251
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
