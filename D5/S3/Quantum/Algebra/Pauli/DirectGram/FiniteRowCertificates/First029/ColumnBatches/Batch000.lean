/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First029/ColumnBatches/Batch000.coefficient_1537_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1537_0000 :
    rowColumnCheck integerGrams directData pair1537 0 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0000
      29 29 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1537.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0000
        1537 0 0 0 29 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1943 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 0 29
        98 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1943 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1537_0067 :
    rowColumnCheck integerGrams directData pair1537 67 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0067
      29 29 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1537.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0067
        1537 67 0 0 29 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1944 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 1 1 29
        106 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1944 ordered_query0096
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1537_0133 :
    rowColumnCheck integerGrams directData pair1537 133 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0133
      29 29 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1537.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0133
        1537 133 0 0 29 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 2 29
        234 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1945 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1537_0198 :
    rowColumnCheck integerGrams directData pair1537 198 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0198
      29 29 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1537.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0198
        1537 198 0 0 29 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 3 3 29
        226 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1946 ordered_query0230
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1537_0262 :
    rowColumnCheck integerGrams directData pair1537 262 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0262
      29 29 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1537.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0262
        1537 262 0 0 29 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1947 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 4 29
        102 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1947 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1537_0325 :
    rowColumnCheck integerGrams directData pair1537 325 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0325
      29 29 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0325
        1537 325 0 0 29 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1948 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 5 5 29
        110 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1948 ordered_query0364
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_0387 :
    rowColumnCheck integerGrams directData pair1537 387 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0387
      29 29 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0387
        1537 387 0 0 29 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1949 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 6 6 29
        238 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1949 ordered_query0431
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_0448 :
    rowColumnCheck integerGrams directData pair1537 448 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0448
      29 29 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0448
        1537 448 0 0 29 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1950 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 7 7 29
        230 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1950 ordered_query0498
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_0508 :
    rowColumnCheck integerGrams directData pair1537 508 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0508
      29 29 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1537.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0508
        1537 508 0 0 29 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1951 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 8 29
        38 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1537_0567 :
    rowColumnCheck integerGrams directData pair1537 567 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0567
      29 29 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0567
        1537 567 0 0 29 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1952 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 9 9 29
        46 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1952 ordered_query0632
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_0625 :
    rowColumnCheck integerGrams directData pair1537 625 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0625
      29 29 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0625
        1537 625 0 0 29 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1953 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 10 10 29
        174 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1953 ordered_query0699
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_0682 :
    rowColumnCheck integerGrams directData pair1537 682 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0682
      29 29 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0682
        1537 682 0 0 29 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1954 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 11 11 29
        166 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1954 ordered_query0766
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_0738 :
    rowColumnCheck integerGrams directData pair1537 738 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0738
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0738
      29 29 12 12 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1537.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0738
        1537 738 0 0 29 12 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1955 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 12 29
        34 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1955 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1537_0793 :
    rowColumnCheck integerGrams directData pair1537 793 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0793
      29 29 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1537.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0793
        1537 793 0 0 29 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1956 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 13 13 29
        42 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1956 ordered_query0900
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1537_0847 :
    rowColumnCheck integerGrams directData pair1537 847 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0847
      29 29 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1537.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0847
        1537 847 0 0 29 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1957 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 14 14 29
        170 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1957 ordered_query0967
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1537_0900 :
    rowColumnCheck integerGrams directData pair1537 900 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0900
      29 29 15 15 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1537.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0900
        1537 900 0 0 29 15 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1958 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 15 15 29
        162 2 13 4 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1958 ordered_query1034
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0368 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1537_0952 :
    rowColumnCheck integerGrams directData pair1537 952 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair0952
      29 29 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1537.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair0952
        1537 952 0 0 29 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1959 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 16 29
        96 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1537_1003 :
    rowColumnCheck integerGrams directData pair1537 1003 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1003
      29 29 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1003
        1537 1003 0 0 29 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1960 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 17 17 29
        104 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1960 ordered_query1168
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_1053 :
    rowColumnCheck integerGrams directData pair1537 1053 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1053
      29 29 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1053
        1537 1053 0 0 29 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1961 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 18 29
        232 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1961 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_1102 :
    rowColumnCheck integerGrams directData pair1537 1102 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1102
      29 29 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1102
        1537 1102 0 0 29 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1962 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 19 19 29
        224 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1962 ordered_query1302
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_1150 :
    rowColumnCheck integerGrams directData pair1537 1150 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1150
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1150
      29 29 20 20 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1537.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1150
        1537 1150 0 0 29 20 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1963 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 20 29
        100 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1963 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1537_1197 :
    rowColumnCheck integerGrams directData pair1537 1197 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1197
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1197
      29 29 21 21 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1537.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1197
        1537 1197 0 0 29 21 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1964 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 21 29
        36 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1964 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1537_1243 :
    rowColumnCheck integerGrams directData pair1537 1243 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1243
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1243
      29 29 22 22 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1537.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1243
        1537 1243 0 0 29 22 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 22 29
        32 1 26 36 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1965 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1076 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1537_1288 :
    rowColumnCheck integerGrams directData pair1537 1288 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1288
      29 29 23 23 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1537.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1288
        1537 1288 0 0 29 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 23 29
        64 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1966 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1537_1332 :
    rowColumnCheck integerGrams directData pair1537 1332 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1332
      29 29 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1537.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1332
        1537 1332 0 0 29 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 24 29
        72 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1967 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1537_1375 :
    rowColumnCheck integerGrams directData pair1537 1375 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1375
      29 29 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1537.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1375
        1537 1375 0 0 29 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1968 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 25 29
        200 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1968 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1537_1417 :
    rowColumnCheck integerGrams directData pair1537 1417 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1417
      29 29 26 26 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1537.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1417
        1537 1417 0 0 29 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1969 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 26 29
        192 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1969 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1537_1458 :
    rowColumnCheck integerGrams directData pair1537 1458 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1458
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1458
      29 29 27 27 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1537.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1458
        1537 1458 0 0 29 27 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1970 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 27 29
        68 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1970 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1537_1498 :
    rowColumnCheck integerGrams directData pair1537 1498 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1498
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1498
      29 29 28 28 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1537.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1498
        1537 1498 0 0 29 28 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1971 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 28 29
        4 1 35 25 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1971 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1537_1537 :
    rowColumnCheck integerGrams directData pair1537 1537 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1537
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1537
      29 29 29 29 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1537.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1537
        1537 1537 0 0 29 29 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1972 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 29 29
        0 0 29 29 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1972 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1537_1575 :
    rowColumnCheck integerGrams directData pair1537 1575 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1575
      29 29 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1537.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1575
        1537 1575 0 0 29 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1973 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 30 29
        66 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1973 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1537_1612 :
    rowColumnCheck integerGrams directData pair1537 1612 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1612
      29 29 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1612
        1537 1612 0 0 29 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1974 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 31 31 29
        74 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1974 ordered_query2106
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_1648 :
    rowColumnCheck integerGrams directData pair1537 1648 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1648
      29 29 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1648
        1537 1648 0 0 29 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1975 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 32 29
        202 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1975 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1537_1683 :
    rowColumnCheck integerGrams directData pair1537 1683 = true := by
  apply row_decoded_column integerGrams directData pair1537 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1537 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1537 pair1683
      29 29 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query1537.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1537 pair1683
        1537 1683 0 0 29 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1537 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1976 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 33 33 29
        194 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1976 ordered_query2240
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
