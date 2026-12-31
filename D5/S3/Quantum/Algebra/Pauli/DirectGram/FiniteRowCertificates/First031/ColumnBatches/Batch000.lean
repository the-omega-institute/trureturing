/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First031/ColumnBatches/Batch000.coefficient_1612_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1612_0000 :
    rowColumnCheck integerGrams directData pair1612 0 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0000
      31 31 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1612.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0000
        1612 0 0 0 31 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 0 0 31
        40 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2077 ordered_query0031
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1612_0067 :
    rowColumnCheck integerGrams directData pair1612 67 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0067
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0067
      31 31 1 1 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1612.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0067
        1612 67 0 0 31 1 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 1 1 31
        32 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2078 ordered_query0098
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1612_0133 :
    rowColumnCheck integerGrams directData pair1612 133 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0133
      31 31 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1612.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0133
        1612 133 0 0 31 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 2 2 31
        160 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2079 ordered_query0165
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1612_0198 :
    rowColumnCheck integerGrams directData pair1612 198 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0198
      31 31 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1612.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0198
        1612 198 0 0 31 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 3 31
        168 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2080 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1612_0262 :
    rowColumnCheck integerGrams directData pair1612 262 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0262
      31 31 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1612.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0262
        1612 262 0 0 31 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 4 4 31
        44 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2081 ordered_query0299
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1612_0325 :
    rowColumnCheck integerGrams directData pair1612 325 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0325
      31 31 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1612.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0325
        1612 325 0 0 31 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 5 31
        36 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2082 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1612_0387 :
    rowColumnCheck integerGrams directData pair1612 387 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0387
      31 31 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0387
        1612 387 0 0 31 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 6 31
        164 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2083 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_0448 :
    rowColumnCheck integerGrams directData pair1612 448 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0448
      31 31 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0448
        1612 448 0 0 31 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 7 31
        172 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2084 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_0508 :
    rowColumnCheck integerGrams directData pair1612 508 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0508
      31 31 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1612.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0508
        1612 508 0 0 31 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 8 8 31
        108 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2085 ordered_query0567
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1612_0567 :
    rowColumnCheck integerGrams directData pair1612 567 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0567
      31 31 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1612.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0567
        1612 567 0 0 31 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 9 9 31
        100 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2086 ordered_query0634
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1612_0625 :
    rowColumnCheck integerGrams directData pair1612 625 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0625
      31 31 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0625
        1612 625 0 0 31 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 10 10 31
        228 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2087 ordered_query0701
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_0682 :
    rowColumnCheck integerGrams directData pair1612 682 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0682
      31 31 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0682
        1612 682 0 0 31 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 11 11 31
        236 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2088 ordered_query0768
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_0738 :
    rowColumnCheck integerGrams directData pair1612 738 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0738
      31 31 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1612.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0738
        1612 738 0 0 31 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 12 12 31
        104 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2089 ordered_query0835
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1612_0793 :
    rowColumnCheck integerGrams directData pair1612 793 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0793
      31 31 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1612.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0793
        1612 793 0 0 31 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 13 13 31
        96 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2090 ordered_query0902
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1612_0847 :
    rowColumnCheck integerGrams directData pair1612 847 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0847
      31 31 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0847
        1612 847 0 0 31 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 14 14 31
        224 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2091 ordered_query0969
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_0900 :
    rowColumnCheck integerGrams directData pair1612 900 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0900
      31 31 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0900
        1612 900 0 0 31 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 15 15 31
        232 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2092 ordered_query1036
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_0952 :
    rowColumnCheck integerGrams directData pair1612 952 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair0952
      31 31 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1612.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair0952
        1612 952 0 0 31 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 16 16 31
        42 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2093 ordered_query1103
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1612_1003 :
    rowColumnCheck integerGrams directData pair1612 1003 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1003
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1003
      31 31 17 17 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1612.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1003
        1612 1003 0 0 31 17 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 17 17 31
        34 1 31 21 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2094 ordered_query1170
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1612_1053 :
    rowColumnCheck integerGrams directData pair1612 1053 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1053
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1053
      31 31 18 18 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1612.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1053
        1612 1053 0 0 31 18 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 18 18 31
        162 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2095 ordered_query1237
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1612_1102 :
    rowColumnCheck integerGrams directData pair1612 1102 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1102
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1102
      31 31 19 19 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1612.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1102
        1612 1102 0 0 31 19 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 19 19 31
        170 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2096 ordered_query1304
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1612_1150 :
    rowColumnCheck integerGrams directData pair1612 1150 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1150
      31 31 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1150
        1612 1150 0 0 31 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 20 20 31
        46 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2097 ordered_query1371
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_1197 :
    rowColumnCheck integerGrams directData pair1612 1197 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1197
      31 31 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1197
        1612 1197 0 0 31 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 21 21 31
        110 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2098 ordered_query1438
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_1243 :
    rowColumnCheck integerGrams directData pair1612 1243 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1243
      31 31 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1243
        1612 1243 0 0 31 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 22 22 31
        106 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2099 ordered_query1505
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_1288 :
    rowColumnCheck integerGrams directData pair1612 1288 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1288
      31 31 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1612.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1288
        1612 1288 0 0 31 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 23 23 31
        10 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2100 ordered_query1572
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1612_1332 :
    rowColumnCheck integerGrams directData pair1612 1332 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1332
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1332
      31 31 24 24 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1612.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1332
        1612 1332 0 0 31 24 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 24 24 31
        2 1 31 21 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2101 ordered_query1639
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1612_1375 :
    rowColumnCheck integerGrams directData pair1612 1375 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1375
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1375
      31 31 25 25 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1612.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1375
        1612 1375 0 0 31 25 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 25 25 31
        130 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2102 ordered_query1706
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1612_1417 :
    rowColumnCheck integerGrams directData pair1612 1417 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1417
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1417
      31 31 26 26 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1612.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1417
        1612 1417 0 0 31 26 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 26 26 31
        138 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2103 ordered_query1773
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1612_1458 :
    rowColumnCheck integerGrams directData pair1612 1458 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1458
      31 31 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1458
        1612 1458 0 0 31 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 27 27 31
        14 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2104 ordered_query1840
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_1498 :
    rowColumnCheck integerGrams directData pair1612 1498 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1498
      31 31 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1498
        1612 1498 0 0 31 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 28 28 31
        78 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2105 ordered_query1907
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_1537 :
    rowColumnCheck integerGrams directData pair1612 1537 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1537
      31 31 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query1612.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1537
        1612 1537 0 0 31 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 29 29 31
        74 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2106 ordered_query1974
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1612_1575 :
    rowColumnCheck integerGrams directData pair1612 1575 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1575
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1575
      31 31 30 30 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1612.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1575
        1612 1575 0 0 31 30 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 30 31
        8 1 16 6 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2107 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0646 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1612_1612 :
    rowColumnCheck integerGrams directData pair1612 1612 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1612
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1612
      31 31 31 31 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1612.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1612
        1612 1612 0 0 31 31 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 31 31
        0 0 31 31 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2108 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1612_1648 :
    rowColumnCheck integerGrams directData pair1612 1648 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1648
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1648
      31 31 32 32 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1612.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1648
        1612 1648 0 0 31 32 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 32 31
        128 1 36 26 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2109 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1612_1683 :
    rowColumnCheck integerGrams directData pair1612 1683 = true := by
  apply row_decoded_column integerGrams directData pair1612 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1612 pair1683
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1612 pair1683
      31 31 33 33 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1612.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1612 pair1683
        1612 1683 0 0 31 33 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1612 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 33 31
        136 1 26 36 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2110 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1076 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
