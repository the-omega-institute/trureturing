/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042/ColumnBatches/Batch000.coefficient_1953_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Entries042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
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

theorem coefficient_1953_0000 :
    rowColumnCheck integerGrams directData pair1953 0 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0000
      42 42 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1953.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0000
        1953 0 0 0 42 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 0 42
        69 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2814 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1953_0067 :
    rowColumnCheck integerGrams directData pair1953 67 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0067
      42 42 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0067
        1953 67 0 0 42 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 1 42
        77 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2815 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_0133 :
    rowColumnCheck integerGrams directData pair1953 133 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0133
      42 42 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0133
        1953 133 0 0 42 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2816 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 2 42
        205 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2816 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_0198 :
    rowColumnCheck integerGrams directData pair1953 198 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0198
      42 42 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0198
        1953 198 0 0 42 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 3 42
        197 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2817 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_0262 :
    rowColumnCheck integerGrams directData pair1953 262 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0262
      42 42 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1953.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0262
        1953 262 0 0 42 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 4 42
        65 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1953_0325 :
    rowColumnCheck integerGrams directData pair1953 325 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0325
      42 42 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0325
        1953 325 0 0 42 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 5 5 42
        73 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2819 ordered_query0377
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0387 :
    rowColumnCheck integerGrams directData pair1953 387 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0387
      42 42 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0387
        1953 387 0 0 42 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 6 42
        201 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2820 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0448 :
    rowColumnCheck integerGrams directData pair1953 448 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0448
      42 42 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0448
        1953 448 0 0 42 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 7 7 42
        193 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2821 ordered_query0511
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0508 :
    rowColumnCheck integerGrams directData pair1953 508 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0508
      42 42 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1953.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0508
        1953 508 0 0 42 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 8 42
        1 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2822 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1953_0567 :
    rowColumnCheck integerGrams directData pair1953 567 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0567
      42 42 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1953.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0567
        1953 567 0 0 42 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 9 9 42
        9 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2823 ordered_query0645
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1953_0625 :
    rowColumnCheck integerGrams directData pair1953 625 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0625
      42 42 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1953.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0625
        1953 625 0 0 42 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 10 42
        137 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2824 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1953_0682 :
    rowColumnCheck integerGrams directData pair1953 682 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0682
      42 42 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1953.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0682
        1953 682 0 0 42 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 11 42
        129 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2825 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1953_0738 :
    rowColumnCheck integerGrams directData pair1953 738 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0738
      42 42 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1953.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0738
        1953 738 0 0 42 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 12 42
        5 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1953_0793 :
    rowColumnCheck integerGrams directData pair1953 793 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0793
      42 42 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0793
        1953 793 0 0 42 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 13 13 42
        13 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2827 ordered_query0913
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0847 :
    rowColumnCheck integerGrams directData pair1953 847 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0847
      42 42 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0847
        1953 847 0 0 42 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 14 42
        141 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0900 :
    rowColumnCheck integerGrams directData pair1953 900 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0900
      42 42 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0900
        1953 900 0 0 42 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 15 42
        133 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_0952 :
    rowColumnCheck integerGrams directData pair1953 952 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair0952
      42 42 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair0952
        1953 952 0 0 42 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2830 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 16 16 42
        71 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2830 ordered_query1114
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_1003 :
    rowColumnCheck integerGrams directData pair1953 1003 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1003
      42 42 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1003
        1953 1003 0 0 42 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2831 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 17 17 42
        79 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2831 ordered_query1181
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1953_1053 :
    rowColumnCheck integerGrams directData pair1953 1053 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1053
      42 42 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1053
        1953 1053 0 0 42 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 18 18 42
        207 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2832 ordered_query1248
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1953_1102 :
    rowColumnCheck integerGrams directData pair1953 1102 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1102
      42 42 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1102
        1953 1102 0 0 42 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2833 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 19 19 42
        199 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2833 ordered_query1315
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1953_1150 :
    rowColumnCheck integerGrams directData pair1953 1150 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1150
      42 42 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1150
        1953 1150 0 0 42 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 20 20 42
        67 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2834 ordered_query1382
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_1197 :
    rowColumnCheck integerGrams directData pair1953 1197 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1197
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1197
      42 42 21 21 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1953.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1197
        1953 1197 0 0 42 21 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 21 21 42
        3 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2835 ordered_query1449
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1953_1243 :
    rowColumnCheck integerGrams directData pair1953 1243 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1243
      42 42 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1243
        1953 1243 0 0 42 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2836 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 22 22 42
        7 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2836 ordered_query1516
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_1288 :
    rowColumnCheck integerGrams directData pair1953 1288 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1288
      42 42 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1288
        1953 1288 0 0 42 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 23 23 42
        103 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2837 ordered_query1583
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_1332 :
    rowColumnCheck integerGrams directData pair1953 1332 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1332
      42 42 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1332
        1953 1332 0 0 42 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 24 24 42
        111 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2838 ordered_query1650
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1953_1375 :
    rowColumnCheck integerGrams directData pair1953 1375 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1375
      42 42 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1375
        1953 1375 0 0 42 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 25 25 42
        239 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2839 ordered_query1717
        mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1953_1417 :
    rowColumnCheck integerGrams directData pair1953 1417 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1417
      42 42 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1417
        1953 1417 0 0 42 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2840 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 26 26 42
        231 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2840 ordered_query1784
        mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1953_1458 :
    rowColumnCheck integerGrams directData pair1953 1458 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1458
      42 42 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1458
        1953 1458 0 0 42 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 27 27 42
        99 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2841 ordered_query1851
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_1498 :
    rowColumnCheck integerGrams directData pair1953 1498 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1498
      42 42 28 28 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1953.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1498
        1953 1498 0 0 42 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2842 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 28 28 42
        35 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2842 ordered_query1918
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1953_1537 :
    rowColumnCheck integerGrams directData pair1953 1537 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1537
      42 42 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query1953.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1537
        1953 1537 0 0 42 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2843 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 29 29 42
        39 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2843 ordered_query1985
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1953_1575 :
    rowColumnCheck integerGrams directData pair1953 1575 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1575
      42 42 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1953.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1575
        1953 1575 0 0 42 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2844 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 30 30 42
        101 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2844 ordered_query2052
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1953_1612 :
    rowColumnCheck integerGrams directData pair1953 1612 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1612
      42 42 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1612
        1953 1612 0 0 42 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2845 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 31 31 42
        109 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2845 ordered_query2119
        mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1953_1648 :
    rowColumnCheck integerGrams directData pair1953 1648 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1648
      42 42 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1648
        1953 1648 0 0 42 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2846 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 32 32 42
        237 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2846 ordered_query2186
        mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1953_1683 :
    rowColumnCheck integerGrams directData pair1953 1683 = true := by
  apply row_decoded_column integerGrams directData pair1953 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1953 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1953 pair1683
      42 42 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1953.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1953 pair1683
        1953 1683 0 0 42 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1953 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2847 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 33 33 42
        229 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2847 ordered_query2253
        mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
