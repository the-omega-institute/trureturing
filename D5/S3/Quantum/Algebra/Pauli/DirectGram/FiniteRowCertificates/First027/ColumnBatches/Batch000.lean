/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch000.coefficient_1458_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1458_0000 :
    rowColumnCheck integerGrams directData pair1458 0 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0000
      27 27 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1458.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0000
        1458 0 0 0 27 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 0 27
        38 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1809 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1458_0067 :
    rowColumnCheck integerGrams directData pair1458 67 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0067
      27 27 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1458.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0067
        1458 67 0 0 27 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1810 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 1 1 27
        46 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1810 ordered_query0094
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1458_0133 :
    rowColumnCheck integerGrams directData pair1458 133 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0133
      27 27 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1458.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0133
        1458 133 0 0 27 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1811 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 2 2 27
        174 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1811 ordered_query0161
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1458_0198 :
    rowColumnCheck integerGrams directData pair1458 198 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0198
      27 27 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1458.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0198
        1458 198 0 0 27 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1812 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 3 3 27
        166 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1812 ordered_query0228
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1458_0262 :
    rowColumnCheck integerGrams directData pair1458 262 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0262
      27 27 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1458.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0262
        1458 262 0 0 27 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1813 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 4 27
        34 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1813 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1458_0325 :
    rowColumnCheck integerGrams directData pair1458 325 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0325
      27 27 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1458.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0325
        1458 325 0 0 27 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 5 5 27
        42 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1814 ordered_query0362
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1458_0387 :
    rowColumnCheck integerGrams directData pair1458 387 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0387
      27 27 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1458.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0387
        1458 387 0 0 27 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 6 6 27
        170 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1815 ordered_query0429
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1458_0448 :
    rowColumnCheck integerGrams directData pair1458 448 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0448
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0448
      27 27 7 7 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1458.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0448
        1458 448 0 0 27 7 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1816 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 7 7 27
        162 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1816 ordered_query0496
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1458_0508 :
    rowColumnCheck integerGrams directData pair1458 508 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0508
      27 27 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1458.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0508
        1458 508 0 0 27 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 8 27
        98 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1817 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1458_0567 :
    rowColumnCheck integerGrams directData pair1458 567 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0567
      27 27 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0567
        1458 567 0 0 27 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 9 9 27
        106 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1818 ordered_query0630
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_0625 :
    rowColumnCheck integerGrams directData pair1458 625 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0625
      27 27 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0625
        1458 625 0 0 27 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 10 10 27
        234 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1819 ordered_query0697
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_0682 :
    rowColumnCheck integerGrams directData pair1458 682 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0682
      27 27 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0682
        1458 682 0 0 27 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 11 11 27
        226 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1820 ordered_query0764
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_0738 :
    rowColumnCheck integerGrams directData pair1458 738 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0738
      27 27 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1458.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0738
        1458 738 0 0 27 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 12 27
        102 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1821 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1458_0793 :
    rowColumnCheck integerGrams directData pair1458 793 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0793
      27 27 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0793
        1458 793 0 0 27 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 13 13 27
        110 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1822 ordered_query0898
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_0847 :
    rowColumnCheck integerGrams directData pair1458 847 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0847
      27 27 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0847
        1458 847 0 0 27 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 14 27
        238 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1823 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_0900 :
    rowColumnCheck integerGrams directData pair1458 900 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0900
      27 27 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0900
        1458 900 0 0 27 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 15 15 27
        230 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1824 ordered_query1032
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_0952 :
    rowColumnCheck integerGrams directData pair1458 952 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair0952
      27 27 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1458.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair0952
        1458 952 0 0 27 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 16 27
        36 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1458_1003 :
    rowColumnCheck integerGrams directData pair1458 1003 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1003
      27 27 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1003
        1458 1003 0 0 27 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 17 17 27
        44 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1826 ordered_query1166
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_1053 :
    rowColumnCheck integerGrams directData pair1458 1053 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1053
      27 27 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1053
        1458 1053 0 0 27 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 18 18 27
        172 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1827 ordered_query1233
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_1102 :
    rowColumnCheck integerGrams directData pair1458 1102 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1102
      27 27 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1102
        1458 1102 0 0 27 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 19 19 27
        164 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1828 ordered_query1300
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_1150 :
    rowColumnCheck integerGrams directData pair1458 1150 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1150
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1150
      27 27 20 20 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1458.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1150
        1458 1150 0 0 27 20 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 20 27
        32 1 24 34 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1829 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0994 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1458_1197 :
    rowColumnCheck integerGrams directData pair1458 1197 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1197
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1197
      27 27 21 21 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1458.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1197
        1458 1197 0 0 27 21 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1830 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 21 21 27
        96 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1830 ordered_query1434
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1458_1243 :
    rowColumnCheck integerGrams directData pair1458 1243 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1243
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1243
      27 27 22 22 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1458.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1243
        1458 1243 0 0 27 22 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1831 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 22 27
        100 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1831 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1458_1288 :
    rowColumnCheck integerGrams directData pair1458 1288 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1288
      27 27 23 23 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1458.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1288
        1458 1288 0 0 27 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 23 27
        4 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1832 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1458_1332 :
    rowColumnCheck integerGrams directData pair1458 1332 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1332
      27 27 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1458.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1332
        1458 1332 0 0 27 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1833 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 24 27
        12 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1833 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1458_1375 :
    rowColumnCheck integerGrams directData pair1458 1375 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1375
      27 27 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1458.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1375
        1458 1375 0 0 27 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 25 27
        140 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1834 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1458_1417 :
    rowColumnCheck integerGrams directData pair1458 1417 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1417
      27 27 26 26 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1458.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1417
        1458 1417 0 0 27 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 26 27
        132 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1835 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1458_1458 :
    rowColumnCheck integerGrams directData pair1458 1458 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1458
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1458
      27 27 27 27 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1458.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1458
        1458 1458 0 0 27 27 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1836 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 27 27
        0 0 27 27 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1836 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1458_1498 :
    rowColumnCheck integerGrams directData pair1458 1498 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1498
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1498
      27 27 28 28 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1458.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1498
        1458 1498 0 0 27 28 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 28 27
        64 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1837 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1458_1537 :
    rowColumnCheck integerGrams directData pair1458 1537 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1537
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1537
      27 27 29 29 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1458.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1537
        1458 1537 0 0 27 29 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 29 27
        68 1 25 35 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1838 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1458_1575 :
    rowColumnCheck integerGrams directData pair1458 1575 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1575
      27 27 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1458.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1575
        1458 1575 0 0 27 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 30 27
        6 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1458_1612 :
    rowColumnCheck integerGrams directData pair1458 1612 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1612
      27 27 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1612
        1458 1612 0 0 27 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1840 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 31 31 27
        14 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1840 ordered_query2104
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_1648 :
    rowColumnCheck integerGrams directData pair1458 1648 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1648
      27 27 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1648
        1458 1648 0 0 27 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 32 32 27
        142 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1841 ordered_query2171
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1458_1683 :
    rowColumnCheck integerGrams directData pair1458 1683 = true := by
  apply row_decoded_column integerGrams directData pair1458 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1458 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1458 pair1683
      27 27 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query1458.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1458 pair1683
        1458 1683 0 0 27 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1458 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1842 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 33 33 27
        134 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1842 ordered_query2238
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
