/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch000.coefficient_1978_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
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

theorem coefficient_1978_0000 :
    rowColumnCheck integerGrams directData pair1978 0 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0000
      43 43 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1978.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0000
        1978 0 0 0 43 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2881 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 0 0 43
        65 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2881 ordered_query0043
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1978_0067 :
    rowColumnCheck integerGrams directData pair1978 67 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0067
      43 43 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1978.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0067
        1978 67 0 0 43 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 1 1 43
        73 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2882 ordered_query0110
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1978_0133 :
    rowColumnCheck integerGrams directData pair1978 133 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0133
      43 43 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1978.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0133
        1978 133 0 0 43 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2883 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 2 2 43
        201 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2883 ordered_query0177
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1978_0198 :
    rowColumnCheck integerGrams directData pair1978 198 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0198
      43 43 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1978.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0198
        1978 198 0 0 43 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 3 3 43
        193 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2884 ordered_query0244
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1978_0262 :
    rowColumnCheck integerGrams directData pair1978 262 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0262
      43 43 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1978.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0262
        1978 262 0 0 43 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2885 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 4 4 43
        69 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2885 ordered_query0311
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1978_0325 :
    rowColumnCheck integerGrams directData pair1978 325 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0325
      43 43 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0325
        1978 325 0 0 43 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2886 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 5 5 43
        77 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2886 ordered_query0378
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_0387 :
    rowColumnCheck integerGrams directData pair1978 387 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0387
      43 43 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0387
        1978 387 0 0 43 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2887 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 6 6 43
        205 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2887 ordered_query0445
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_0448 :
    rowColumnCheck integerGrams directData pair1978 448 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0448
      43 43 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0448
        1978 448 0 0 43 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2888 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 7 7 43
        197 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2888 ordered_query0512
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_0508 :
    rowColumnCheck integerGrams directData pair1978 508 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0508
      43 43 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1978.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0508
        1978 508 0 0 43 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2889 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 8 43
        5 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2889 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1978_0567 :
    rowColumnCheck integerGrams directData pair1978 567 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0567
      43 43 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0567
        1978 567 0 0 43 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2890 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 9 9 43
        13 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2890 ordered_query0646
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_0625 :
    rowColumnCheck integerGrams directData pair1978 625 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0625
      43 43 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0625
        1978 625 0 0 43 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2891 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 10 10 43
        141 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2891 ordered_query0713
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_0682 :
    rowColumnCheck integerGrams directData pair1978 682 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0682
      43 43 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0682
        1978 682 0 0 43 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 11 11 43
        133 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2892 ordered_query0780
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_0738 :
    rowColumnCheck integerGrams directData pair1978 738 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0738
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0738
      43 43 12 12 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1978.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0738
        1978 738 0 0 43 12 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2893 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 12 43
        1 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2893 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1978_0793 :
    rowColumnCheck integerGrams directData pair1978 793 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0793
      43 43 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0793
        1978 793 0 0 43 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 13 13 43
        9 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2894 ordered_query0914
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_0847 :
    rowColumnCheck integerGrams directData pair1978 847 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0847
      43 43 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0847
        1978 847 0 0 43 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2895 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 14 14 43
        137 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2895 ordered_query0981
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_0900 :
    rowColumnCheck integerGrams directData pair1978 900 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0900
      43 43 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0900
        1978 900 0 0 43 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2896 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 15 15 43
        129 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2896 ordered_query1048
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_0952 :
    rowColumnCheck integerGrams directData pair1978 952 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair0952
      43 43 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1978.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair0952
        1978 952 0 0 43 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2897 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 16 16 43
        67 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2897 ordered_query1115
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1978_1003 :
    rowColumnCheck integerGrams directData pair1978 1003 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1003
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1003
      43 43 17 17 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1003
        1978 1003 0 0 43 17 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2898 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 17 17 43
        75 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2898 ordered_query1182
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1978_1053 :
    rowColumnCheck integerGrams directData pair1978 1053 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1053
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1053
      43 43 18 18 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1053
        1978 1053 0 0 43 18 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2899 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 18 18 43
        203 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2899 ordered_query1249
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1978_1102 :
    rowColumnCheck integerGrams directData pair1978 1102 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1102
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1102
      43 43 19 19 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1102
        1978 1102 0 0 43 19 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 19 19 43
        195 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2900 ordered_query1316
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1978_1150 :
    rowColumnCheck integerGrams directData pair1978 1150 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1150
      43 43 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1150
        1978 1150 0 0 43 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2901 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 20 20 43
        71 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2901 ordered_query1383
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_1197 :
    rowColumnCheck integerGrams directData pair1978 1197 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1197
      43 43 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1197
        1978 1197 0 0 43 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 21 21 43
        7 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2902 ordered_query1450
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_1243 :
    rowColumnCheck integerGrams directData pair1978 1243 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1243
      43 43 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1243
        1978 1243 0 0 43 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 22 22 43
        3 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2903 ordered_query1517
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_1288 :
    rowColumnCheck integerGrams directData pair1978 1288 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1288
      43 43 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1978.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1288
        1978 1288 0 0 43 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2904 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 23 23 43
        99 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2904 ordered_query1584
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1978_1332 :
    rowColumnCheck integerGrams directData pair1978 1332 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1332
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1332
      43 43 24 24 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1332
        1978 1332 0 0 43 24 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 24 24 43
        107 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2905 ordered_query1651
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1978_1375 :
    rowColumnCheck integerGrams directData pair1978 1375 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1375
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1375
      43 43 25 25 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1375
        1978 1375 0 0 43 25 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2906 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 25 25 43
        235 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2906 ordered_query1718
        mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1978_1417 :
    rowColumnCheck integerGrams directData pair1978 1417 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1417
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1417
      43 43 26 26 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1417
        1978 1417 0 0 43 26 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2907 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 26 26 43
        227 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2907 ordered_query1785
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1978_1458 :
    rowColumnCheck integerGrams directData pair1978 1458 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1458
      43 43 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1458
        1978 1458 0 0 43 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 27 27 43
        103 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2908 ordered_query1852
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_1498 :
    rowColumnCheck integerGrams directData pair1978 1498 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1498
      43 43 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1498
        1978 1498 0 0 43 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2909 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 28 28 43
        39 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2909 ordered_query1919
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_1537 :
    rowColumnCheck integerGrams directData pair1978 1537 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1537
      43 43 29 29 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1537
        1978 1537 0 0 43 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2910 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 29 29 43
        35 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2910 ordered_query1986
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_1575 :
    rowColumnCheck integerGrams directData pair1978 1575 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1575
      43 43 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1978.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1575
        1978 1575 0 0 43 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2911 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 30 30 43
        97 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2911 ordered_query2053
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1978_1612 :
    rowColumnCheck integerGrams directData pair1978 1612 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1612
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1612
      43 43 31 31 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1612
        1978 1612 0 0 43 31 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2912 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 31 31 43
        105 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2912 ordered_query2120
        mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1978_1648 :
    rowColumnCheck integerGrams directData pair1978 1648 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1648
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1648
      43 43 32 32 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1648
        1978 1648 0 0 43 32 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 32 32 43
        233 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2913 ordered_query2187
        mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1978_1683 :
    rowColumnCheck integerGrams directData pair1978 1683 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1683
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1683
      43 43 33 33 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1978.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1683
        1978 1683 0 0 43 33 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 33 33 43
        225 4 4 1 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2914 ordered_query2254
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0025 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
