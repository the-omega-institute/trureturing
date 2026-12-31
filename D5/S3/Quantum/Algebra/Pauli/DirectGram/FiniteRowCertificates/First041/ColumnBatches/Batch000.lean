/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First041/ColumnBatches/Batch000.coefficient_1927_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Entries041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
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

theorem coefficient_1927_0000 :
    rowColumnCheck integerGrams directData pair1927 0 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0000
      41 41 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1927.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0000
        1927 0 0 0 41 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 0 0 41
        5 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2747 ordered_query0041
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1927_0067 :
    rowColumnCheck integerGrams directData pair1927 67 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0067
      41 41 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1927.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0067
        1927 67 0 0 41 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 1 1 41
        13 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2748 ordered_query0108
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1927_0133 :
    rowColumnCheck integerGrams directData pair1927 133 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0133
      41 41 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1927.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0133
        1927 133 0 0 41 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 2 2 41
        141 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2749 ordered_query0175
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1927_0198 :
    rowColumnCheck integerGrams directData pair1927 198 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0198
      41 41 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1927.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0198
        1927 198 0 0 41 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 3 3 41
        133 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2750 ordered_query0242
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1927_0262 :
    rowColumnCheck integerGrams directData pair1927 262 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0262
      41 41 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1927.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0262
        1927 262 0 0 41 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2751 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 4 41
        1 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2751 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1927_0325 :
    rowColumnCheck integerGrams directData pair1927 325 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0325
      41 41 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1927.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0325
        1927 325 0 0 41 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 5 5 41
        9 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2752 ordered_query0376
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1927_0387 :
    rowColumnCheck integerGrams directData pair1927 387 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0387
      41 41 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1927.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0387
        1927 387 0 0 41 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 6 6 41
        137 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2753 ordered_query0443
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1927_0448 :
    rowColumnCheck integerGrams directData pair1927 448 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0448
      41 41 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1927.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0448
        1927 448 0 0 41 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 7 7 41
        129 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2754 ordered_query0510
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1927_0508 :
    rowColumnCheck integerGrams directData pair1927 508 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0508
      41 41 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1927.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0508
        1927 508 0 0 41 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 8 8 41
        65 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2755 ordered_query0577
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1927_0567 :
    rowColumnCheck integerGrams directData pair1927 567 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0567
      41 41 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0567
        1927 567 0 0 41 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 9 9 41
        73 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2756 ordered_query0644
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_0625 :
    rowColumnCheck integerGrams directData pair1927 625 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0625
      41 41 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0625
        1927 625 0 0 41 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 10 10 41
        201 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2757 ordered_query0711
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_0682 :
    rowColumnCheck integerGrams directData pair1927 682 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0682
      41 41 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0682
        1927 682 0 0 41 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 11 11 41
        193 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2758 ordered_query0778
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_0738 :
    rowColumnCheck integerGrams directData pair1927 738 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0738
      41 41 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1927.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0738
        1927 738 0 0 41 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 12 41
        69 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1927_0793 :
    rowColumnCheck integerGrams directData pair1927 793 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0793
      41 41 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0793
        1927 793 0 0 41 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2760 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 13 13 41
        77 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2760 ordered_query0912
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_0847 :
    rowColumnCheck integerGrams directData pair1927 847 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0847
      41 41 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0847
        1927 847 0 0 41 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 14 14 41
        205 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2761 ordered_query0979
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_0900 :
    rowColumnCheck integerGrams directData pair1927 900 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0900
      41 41 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0900
        1927 900 0 0 41 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 15 15 41
        197 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2762 ordered_query1046
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_0952 :
    rowColumnCheck integerGrams directData pair1927 952 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair0952
      41 41 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1927.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair0952
        1927 952 0 0 41 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 16 16 41
        7 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2763 ordered_query1113
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1927_1003 :
    rowColumnCheck integerGrams directData pair1927 1003 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1003
      41 41 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1003
        1927 1003 0 0 41 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2764 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 17 17 41
        15 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2764 ordered_query1180
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1927_1053 :
    rowColumnCheck integerGrams directData pair1927 1053 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1053
      41 41 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1053
        1927 1053 0 0 41 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 18 18 41
        143 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2765 ordered_query1247
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1927_1102 :
    rowColumnCheck integerGrams directData pair1927 1102 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1102
      41 41 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1102
        1927 1102 0 0 41 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 19 19 41
        135 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2766 ordered_query1314
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1927_1150 :
    rowColumnCheck integerGrams directData pair1927 1150 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1150
      41 41 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1927.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1150
        1927 1150 0 0 41 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 20 41
        3 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2767 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1927_1197 :
    rowColumnCheck integerGrams directData pair1927 1197 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1197
      41 41 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1197
        1927 1197 0 0 41 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 21 21 41
        67 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2768 ordered_query1448
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_1243 :
    rowColumnCheck integerGrams directData pair1927 1243 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1243
      41 41 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1243
        1927 1243 0 0 41 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 22 22 41
        71 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2769 ordered_query1515
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_1288 :
    rowColumnCheck integerGrams directData pair1927 1288 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1288
      41 41 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1927.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1288
        1927 1288 0 0 41 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 23 23 41
        39 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2770 ordered_query1582
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1927_1332 :
    rowColumnCheck integerGrams directData pair1927 1332 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1332
      41 41 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1332
        1927 1332 0 0 41 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 24 24 41
        47 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2771 ordered_query1649
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1927_1375 :
    rowColumnCheck integerGrams directData pair1927 1375 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1375
      41 41 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1375
        1927 1375 0 0 41 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 25 25 41
        175 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2772 ordered_query1716
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1927_1417 :
    rowColumnCheck integerGrams directData pair1927 1417 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1417
      41 41 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1417
        1927 1417 0 0 41 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2773 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 26 26 41
        167 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2773 ordered_query1783
        mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1927_1458 :
    rowColumnCheck integerGrams directData pair1927 1458 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1458
      41 41 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1927.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1458
        1927 1458 0 0 41 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 27 27 41
        35 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2774 ordered_query1850
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1927_1498 :
    rowColumnCheck integerGrams directData pair1927 1498 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1498
      41 41 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1498
        1927 1498 0 0 41 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 28 28 41
        99 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2775 ordered_query1917
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_1537 :
    rowColumnCheck integerGrams directData pair1927 1537 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1537
      41 41 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query1927.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1537
        1927 1537 0 0 41 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 29 29 41
        103 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2776 ordered_query1984
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1927_1575 :
    rowColumnCheck integerGrams directData pair1927 1575 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1575
      41 41 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1927.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1575
        1927 1575 0 0 41 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 30 30 41
        37 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2777 ordered_query2051
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1927_1612 :
    rowColumnCheck integerGrams directData pair1927 1612 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1612
      41 41 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1612
        1927 1612 0 0 41 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2778 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 31 31 41
        45 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2778 ordered_query2118
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1927_1648 :
    rowColumnCheck integerGrams directData pair1927 1648 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1648
      41 41 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1648
        1927 1648 0 0 41 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 32 32 41
        173 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2779 ordered_query2185
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1927_1683 :
    rowColumnCheck integerGrams directData pair1927 1683 = true := by
  apply row_decoded_column integerGrams directData pair1927 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1927 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1927 pair1683
      41 41 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1927.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1927 pair1683
        1927 1683 0 0 41 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1927 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 33 33 41
        165 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2780 ordered_query2252
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
