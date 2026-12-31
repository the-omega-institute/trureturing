/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First028/ColumnBatches/Batch000.coefficient_1498_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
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

theorem coefficient_1498_0000 :
    rowColumnCheck integerGrams directData pair1498 0 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0000
      28 28 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1498.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0000
        1498 0 0 0 28 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 0 0 28
        102 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1876 ordered_query0028
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1498_0067 :
    rowColumnCheck integerGrams directData pair1498 67 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0067
      28 28 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1498.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0067
        1498 67 0 0 28 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1877 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 1 1 28
        110 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1877 ordered_query0095
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1498_0133 :
    rowColumnCheck integerGrams directData pair1498 133 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0133
      28 28 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1498.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0133
        1498 133 0 0 28 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1878 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 2 2 28
        238 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1878 ordered_query0162
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1498_0198 :
    rowColumnCheck integerGrams directData pair1498 198 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0198
      28 28 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1498.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0198
        1498 198 0 0 28 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1879 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 3 3 28
        230 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1879 ordered_query0229
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1498_0262 :
    rowColumnCheck integerGrams directData pair1498 262 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0262
      28 28 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1498.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0262
        1498 262 0 0 28 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 4 4 28
        98 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1880 ordered_query0296
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1498_0325 :
    rowColumnCheck integerGrams directData pair1498 325 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0325
      28 28 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0325
        1498 325 0 0 28 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1881 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 5 5 28
        106 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1881 ordered_query0363
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_0387 :
    rowColumnCheck integerGrams directData pair1498 387 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0387
      28 28 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0387
        1498 387 0 0 28 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 6 6 28
        234 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1882 ordered_query0430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_0448 :
    rowColumnCheck integerGrams directData pair1498 448 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0448
      28 28 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0448
        1498 448 0 0 28 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1883 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 7 7 28
        226 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1883 ordered_query0497
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_0508 :
    rowColumnCheck integerGrams directData pair1498 508 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0508
      28 28 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1498.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0508
        1498 508 0 0 28 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 8 28
        34 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1884 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1498_0567 :
    rowColumnCheck integerGrams directData pair1498 567 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0567
      28 28 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1498.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0567
        1498 567 0 0 28 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1885 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 9 9 28
        42 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1885 ordered_query0631
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1498_0625 :
    rowColumnCheck integerGrams directData pair1498 625 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0625
      28 28 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1498.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0625
        1498 625 0 0 28 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1886 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 10 10 28
        170 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1886 ordered_query0698
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1498_0682 :
    rowColumnCheck integerGrams directData pair1498 682 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0682
      28 28 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1498.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0682
        1498 682 0 0 28 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1887 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 11 11 28
        162 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1887 ordered_query0765
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1498_0738 :
    rowColumnCheck integerGrams directData pair1498 738 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0738
      28 28 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1498.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0738
        1498 738 0 0 28 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1888 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 12 12 28
        38 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1888 ordered_query0832
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1498_0793 :
    rowColumnCheck integerGrams directData pair1498 793 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0793
      28 28 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0793
        1498 793 0 0 28 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1889 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 13 13 28
        46 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1889 ordered_query0899
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_0847 :
    rowColumnCheck integerGrams directData pair1498 847 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0847
      28 28 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0847
        1498 847 0 0 28 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1890 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 14 14 28
        174 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1890 ordered_query0966
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_0900 :
    rowColumnCheck integerGrams directData pair1498 900 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0900
      28 28 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0900
        1498 900 0 0 28 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1891 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 15 15 28
        166 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1891 ordered_query1033
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_0952 :
    rowColumnCheck integerGrams directData pair1498 952 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair0952
      28 28 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1498.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair0952
        1498 952 0 0 28 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 16 16 28
        100 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1892 ordered_query1100
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1498_1003 :
    rowColumnCheck integerGrams directData pair1498 1003 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1003
      28 28 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1003
        1498 1003 0 0 28 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1893 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 17 17 28
        108 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1893 ordered_query1167
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_1053 :
    rowColumnCheck integerGrams directData pair1498 1053 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1053
      28 28 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1053
        1498 1053 0 0 28 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 18 18 28
        236 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1894 ordered_query1234
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_1102 :
    rowColumnCheck integerGrams directData pair1498 1102 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1102
      28 28 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1102
        1498 1102 0 0 28 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1895 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 19 19 28
        228 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1895 ordered_query1301
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_1150 :
    rowColumnCheck integerGrams directData pair1498 1150 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1150
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1150
      28 28 20 20 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1498.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1150
        1498 1150 0 0 28 20 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1896 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 20 20 28
        96 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1896 ordered_query1368
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1498_1197 :
    rowColumnCheck integerGrams directData pair1498 1197 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1197
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1197
      28 28 21 21 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1498.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1197
        1498 1197 0 0 28 21 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1897 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 21 28
        32 1 25 35 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1897 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1498_1243 :
    rowColumnCheck integerGrams directData pair1498 1243 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1243
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1243
      28 28 22 22 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1498.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1243
        1498 1243 0 0 28 22 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1898 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 22 22 28
        36 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1898 ordered_query1502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1498_1288 :
    rowColumnCheck integerGrams directData pair1498 1288 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1288
      28 28 23 23 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1498.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1288
        1498 1288 0 0 28 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1899 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 23 28
        68 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1899 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1498_1332 :
    rowColumnCheck integerGrams directData pair1498 1332 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1332
      28 28 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1498.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1332
        1498 1332 0 0 28 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 24 28
        76 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1900 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1498_1375 :
    rowColumnCheck integerGrams directData pair1498 1375 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1375
      28 28 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1498.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1375
        1498 1375 0 0 28 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1901 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 25 28
        204 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1901 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1498_1417 :
    rowColumnCheck integerGrams directData pair1498 1417 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1417
      28 28 26 26 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1498.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1417
        1498 1417 0 0 28 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 26 28
        196 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1902 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1498_1458 :
    rowColumnCheck integerGrams directData pair1498 1458 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1458
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1458
      28 28 27 27 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1498.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1458
        1498 1458 0 0 28 27 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 27 28
        64 1 25 35 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1903 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1498_1498 :
    rowColumnCheck integerGrams directData pair1498 1498 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1498
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1498
      28 28 28 28 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1498.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1498
        1498 1498 0 0 28 28 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1904 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 28 28
        0 0 28 28 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1904 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1498_1537 :
    rowColumnCheck integerGrams directData pair1498 1537 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1537
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1537
      28 28 29 29 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1498.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1537
        1498 1537 0 0 28 29 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 29 28
        4 1 25 35 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1905 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1498_1575 :
    rowColumnCheck integerGrams directData pair1498 1575 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1575
      28 28 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1498.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1575
        1498 1575 0 0 28 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1906 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 30 30 28
        70 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1906 ordered_query2038
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1498_1612 :
    rowColumnCheck integerGrams directData pair1498 1612 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1612
      28 28 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1612
        1498 1612 0 0 28 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1907 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 31 31 28
        78 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1907 ordered_query2105
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_1648 :
    rowColumnCheck integerGrams directData pair1498 1648 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1648
      28 28 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1648
        1498 1648 0 0 28 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 32 32 28
        206 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1908 ordered_query2172
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1498_1683 :
    rowColumnCheck integerGrams directData pair1498 1683 = true := by
  apply row_decoded_column integerGrams directData pair1498 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1498 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1498 pair1683
      28 28 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query1498.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1498 pair1683
        1498 1683 0 0 28 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1498 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1909 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 33 33 28
        198 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1909 ordered_query2239
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
