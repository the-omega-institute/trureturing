/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First038/ColumnBatches/Batch000.coefficient_1843_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Entries038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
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

theorem coefficient_1843_0000 :
    rowColumnCheck integerGrams directData pair1843 0 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0000
      38 38 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1843.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0000
        1843 0 0 0 38 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 0 38
        9 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2546 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1843_0067 :
    rowColumnCheck integerGrams directData pair1843 67 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0067
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0067
      38 38 1 1 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1843.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0067
        1843 67 0 0 38 1 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 1 38
        1 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2547 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1843_0133 :
    rowColumnCheck integerGrams directData pair1843 133 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0133
      38 38 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1843.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0133
        1843 133 0 0 38 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 2 38
        129 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1843_0198 :
    rowColumnCheck integerGrams directData pair1843 198 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0198
      38 38 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1843.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0198
        1843 198 0 0 38 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 3 38
        137 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1843_0262 :
    rowColumnCheck integerGrams directData pair1843 262 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0262
      38 38 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1843.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0262
        1843 262 0 0 38 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 4 38
        13 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2550 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1843_0325 :
    rowColumnCheck integerGrams directData pair1843 325 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0325
      38 38 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1843.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0325
        1843 325 0 0 38 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 5 38
        5 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2551 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1843_0387 :
    rowColumnCheck integerGrams directData pair1843 387 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0387
      38 38 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0387
        1843 387 0 0 38 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 6 38
        133 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2552 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_0448 :
    rowColumnCheck integerGrams directData pair1843 448 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0448
      38 38 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0448
        1843 448 0 0 38 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 7 38
        141 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_0508 :
    rowColumnCheck integerGrams directData pair1843 508 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0508
      38 38 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1843.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0508
        1843 508 0 0 38 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 8 8 38
        77 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2554 ordered_query0574
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1843_0567 :
    rowColumnCheck integerGrams directData pair1843 567 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0567
      38 38 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1843.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0567
        1843 567 0 0 38 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 9 38
        69 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2555 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1843_0625 :
    rowColumnCheck integerGrams directData pair1843 625 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0625
      38 38 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0625
        1843 625 0 0 38 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 10 10 38
        197 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2556 ordered_query0708
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_0682 :
    rowColumnCheck integerGrams directData pair1843 682 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0682
      38 38 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0682
        1843 682 0 0 38 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 11 38
        205 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2557 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_0738 :
    rowColumnCheck integerGrams directData pair1843 738 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0738
      38 38 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1843.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0738
        1843 738 0 0 38 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 12 12 38
        73 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2558 ordered_query0842
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1843_0793 :
    rowColumnCheck integerGrams directData pair1843 793 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0793
      38 38 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1843.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0793
        1843 793 0 0 38 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 13 38
        65 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2559 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1843_0847 :
    rowColumnCheck integerGrams directData pair1843 847 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0847
      38 38 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0847
        1843 847 0 0 38 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 14 14 38
        193 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2560 ordered_query0976
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_0900 :
    rowColumnCheck integerGrams directData pair1843 900 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0900
      38 38 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0900
        1843 900 0 0 38 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 15 38
        201 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_0952 :
    rowColumnCheck integerGrams directData pair1843 952 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair0952
      38 38 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1843.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair0952
        1843 952 0 0 38 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 16 16 38
        11 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2562 ordered_query1110
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1843_1003 :
    rowColumnCheck integerGrams directData pair1843 1003 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1003
      38 38 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1843.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1003
        1843 1003 0 0 38 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 17 38
        3 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2563 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1843_1053 :
    rowColumnCheck integerGrams directData pair1843 1053 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1053
      38 38 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1053
        1843 1053 0 0 38 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 18 18 38
        131 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2564 ordered_query1244
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_1102 :
    rowColumnCheck integerGrams directData pair1843 1102 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1102
      38 38 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1102
        1843 1102 0 0 38 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 19 19 38
        139 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2565 ordered_query1311
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_1150 :
    rowColumnCheck integerGrams directData pair1843 1150 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1150
      38 38 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1843.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1150
        1843 1150 0 0 38 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 20 20 38
        15 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2566 ordered_query1378
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1843_1197 :
    rowColumnCheck integerGrams directData pair1843 1197 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1197
      38 38 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1843.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1197
        1843 1197 0 0 38 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 21 21 38
        79 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2567 ordered_query1445
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1843_1243 :
    rowColumnCheck integerGrams directData pair1843 1243 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1243
      38 38 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1843.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1243
        1843 1243 0 0 38 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 22 22 38
        75 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2568 ordered_query1512
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1843_1288 :
    rowColumnCheck integerGrams directData pair1843 1288 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1288
      38 38 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1843.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1288
        1843 1288 0 0 38 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 23 23 38
        43 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2569 ordered_query1579
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1843_1332 :
    rowColumnCheck integerGrams directData pair1843 1332 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1332
      38 38 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1843.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1332
        1843 1332 0 0 38 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 24 38
        35 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2570 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1843_1375 :
    rowColumnCheck integerGrams directData pair1843 1375 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1375
      38 38 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1375
        1843 1375 0 0 38 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 25 25 38
        163 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2571 ordered_query1713
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_1417 :
    rowColumnCheck integerGrams directData pair1843 1417 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1417
      38 38 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1417
        1843 1417 0 0 38 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 26 38
        171 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2572 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_1458 :
    rowColumnCheck integerGrams directData pair1843 1458 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1458
      38 38 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1843.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1458
        1843 1458 0 0 38 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 27 27 38
        47 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2573 ordered_query1847
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1843_1498 :
    rowColumnCheck integerGrams directData pair1843 1498 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1498
      38 38 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1843.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1498
        1843 1498 0 0 38 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 28 28 38
        111 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2574 ordered_query1914
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1843_1537 :
    rowColumnCheck integerGrams directData pair1843 1537 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1537
      38 38 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1843.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1537
        1843 1537 0 0 38 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 29 29 38
        107 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2575 ordered_query1981
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1843_1575 :
    rowColumnCheck integerGrams directData pair1843 1575 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1575
      38 38 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1843.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1575
        1843 1575 0 0 38 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 30 30 38
        41 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2576 ordered_query2048
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1843_1612 :
    rowColumnCheck integerGrams directData pair1843 1612 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1612
      38 38 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1843.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1612
        1843 1612 0 0 38 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 31 31 38
        33 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2577 ordered_query2115
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1843_1648 :
    rowColumnCheck integerGrams directData pair1843 1648 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1648
      38 38 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1648
        1843 1648 0 0 38 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 32 32 38
        161 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2578 ordered_query2182
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1843_1683 :
    rowColumnCheck integerGrams directData pair1843 1683 = true := by
  apply row_decoded_column integerGrams directData pair1843 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1843 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1843 pair1683
      38 38 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query1843.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1843 pair1683
        1843 1683 0 0 38 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1843 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 33 33 38
        169 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2579 ordered_query2249
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
