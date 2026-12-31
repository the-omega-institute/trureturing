/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/ColumnBatches/Batch000.coefficient_1053_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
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

theorem coefficient_1053_0000 :
    rowColumnCheck integerGrams directData pair1053 0 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0000
      18 18 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1053.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0000
        1053 0 0 0 18 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 0 18
        138 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1206 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1053_0067 :
    rowColumnCheck integerGrams directData pair1053 67 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0067
      18 18 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1053.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0067
        1053 67 0 0 18 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 1 1 18
        130 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1207 ordered_query0085
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1053_0133 :
    rowColumnCheck integerGrams directData pair1053 133 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0133
      18 18 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1053.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0133
        1053 133 0 0 18 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 2 18
        2 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1208 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1053_0198 :
    rowColumnCheck integerGrams directData pair1053 198 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0198
      18 18 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1053.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0198
        1053 198 0 0 18 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 3 18
        10 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1053_0262 :
    rowColumnCheck integerGrams directData pair1053 262 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0262
      18 18 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1053.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0262
        1053 262 0 0 18 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 4 4 18
        142 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1210 ordered_query0286
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1053_0325 :
    rowColumnCheck integerGrams directData pair1053 325 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0325
      18 18 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0325
        1053 325 0 0 18 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 5 5 18
        134 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1211 ordered_query0353
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_0387 :
    rowColumnCheck integerGrams directData pair1053 387 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0387
      18 18 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1053.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0387
        1053 387 0 0 18 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 6 18
        6 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1212 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1053_0448 :
    rowColumnCheck integerGrams directData pair1053 448 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0448
      18 18 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0448
        1053 448 0 0 18 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 7 7 18
        14 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1213 ordered_query0487
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_0508 :
    rowColumnCheck integerGrams directData pair1053 508 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0508
      18 18 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1053.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0508
        1053 508 0 0 18 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 8 8 18
        206 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1214 ordered_query0554
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1053_0567 :
    rowColumnCheck integerGrams directData pair1053 567 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0567
      18 18 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0567
        1053 567 0 0 18 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 9 9 18
        198 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1215 ordered_query0621
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_0625 :
    rowColumnCheck integerGrams directData pair1053 625 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0625
      18 18 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1053.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0625
        1053 625 0 0 18 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 10 10 18
        70 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1216 ordered_query0688
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1053_0682 :
    rowColumnCheck integerGrams directData pair1053 682 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0682
      18 18 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0682
        1053 682 0 0 18 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 11 11 18
        78 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1217 ordered_query0755
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_0738 :
    rowColumnCheck integerGrams directData pair1053 738 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0738
      18 18 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1053.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0738
        1053 738 0 0 18 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 12 12 18
        202 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1218 ordered_query0822
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1053_0793 :
    rowColumnCheck integerGrams directData pair1053 793 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0793
      18 18 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0793
        1053 793 0 0 18 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 13 13 18
        194 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1219 ordered_query0889
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_0847 :
    rowColumnCheck integerGrams directData pair1053 847 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0847
      18 18 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1053.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0847
        1053 847 0 0 18 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 14 14 18
        66 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1220 ordered_query0956
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1053_0900 :
    rowColumnCheck integerGrams directData pair1053 900 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0900
      18 18 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0900
        1053 900 0 0 18 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 15 15 18
        74 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1221 ordered_query1023
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_0952 :
    rowColumnCheck integerGrams directData pair1053 952 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair0952
      18 18 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1053.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair0952
        1053 952 0 0 18 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 16 18
        136 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1222 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1053_1003 :
    rowColumnCheck integerGrams directData pair1053 1003 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1003
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1003
      18 18 17 17 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1053.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1003
        1053 1003 0 0 18 17 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 17 18
        128 1 24 34 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1223 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0994 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1053_1053 :
    rowColumnCheck integerGrams directData pair1053 1053 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1053
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1053
      18 18 18 18 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1053.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1053
        1053 1053 0 0 18 18 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 18 18
        0 0 18 18 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1224 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1053_1102 :
    rowColumnCheck integerGrams directData pair1053 1102 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1102
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1102
      18 18 19 19 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1053.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1102
        1053 1102 0 0 18 19 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 19 18
        8 1 24 34 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1225 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0994 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1053_1150 :
    rowColumnCheck integerGrams directData pair1053 1150 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1150
      18 18 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1053.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1150
        1053 1150 0 0 18 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 20 18
        140 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1226 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1053_1197 :
    rowColumnCheck integerGrams directData pair1053 1197 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1197
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1197
      18 18 21 21 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1053.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1197
        1053 1197 0 0 18 21 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 21 18
        204 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1227 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1053_1243 :
    rowColumnCheck integerGrams directData pair1053 1243 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1243
      18 18 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1053.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1243
        1053 1243 0 0 18 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 22 18
        200 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1228 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1053_1288 :
    rowColumnCheck integerGrams directData pair1053 1288 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1288
      18 18 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1053.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1288
        1053 1288 0 0 18 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 23 23 18
        168 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1229 ordered_query1559
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1053_1332 :
    rowColumnCheck integerGrams directData pair1053 1332 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1332
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1332
      18 18 24 24 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1053.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1332
        1053 1332 0 0 18 24 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 24 24 18
        160 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1230 ordered_query1626
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1053_1375 :
    rowColumnCheck integerGrams directData pair1053 1375 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1375
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1375
      18 18 25 25 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1053.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1375
        1053 1375 0 0 18 25 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 25 25 18
        32 1 32 22 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1231 ordered_query1693
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1053_1417 :
    rowColumnCheck integerGrams directData pair1053 1417 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1417
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1417
      18 18 26 26 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1053.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1417
        1053 1417 0 0 18 26 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 26 26 18
        40 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1232 ordered_query1760
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1053_1458 :
    rowColumnCheck integerGrams directData pair1053 1458 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1458
      18 18 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1458
        1053 1458 0 0 18 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 27 27 18
        172 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1233 ordered_query1827
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_1498 :
    rowColumnCheck integerGrams directData pair1053 1498 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1498
      18 18 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1498
        1053 1498 0 0 18 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 28 28 18
        236 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1234 ordered_query1894
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_1537 :
    rowColumnCheck integerGrams directData pair1053 1537 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1537
      18 18 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1537
        1053 1537 0 0 18 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 29 29 18
        232 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1235 ordered_query1961
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_1575 :
    rowColumnCheck integerGrams directData pair1053 1575 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1575
      18 18 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1053.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1575
        1053 1575 0 0 18 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 30 30 18
        170 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1236 ordered_query2028
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1053_1612 :
    rowColumnCheck integerGrams directData pair1053 1612 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1612
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1612
      18 18 31 31 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1053.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1612
        1053 1612 0 0 18 31 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 31 31 18
        162 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1237 ordered_query2095
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1053_1648 :
    rowColumnCheck integerGrams directData pair1053 1648 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1648
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1648
      18 18 32 32 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1053.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1648
        1053 1648 0 0 18 32 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 32 32 18
        34 1 22 32 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1238 ordered_query2162
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
