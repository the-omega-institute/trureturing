/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/ColumnBatches/Batch000.coefficient_2088_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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

theorem coefficient_2088_0000 :
    rowColumnCheck integerGrams directData pair2088 0 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0000
      48 48 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2088.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0000
        2088 0 0 0 48 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 0 48
        25 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3216 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2088_0067 :
    rowColumnCheck integerGrams directData pair2088 67 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0067
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0067
      48 48 1 1 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2088.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0067
        2088 67 0 0 48 1 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 1 48
        17 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3217 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2088_0133 :
    rowColumnCheck integerGrams directData pair2088 133 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0133
      48 48 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2088.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0133
        2088 133 0 0 48 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 2 2 48
        145 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3218 ordered_query0182
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2088_0198 :
    rowColumnCheck integerGrams directData pair2088 198 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0198
      48 48 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2088.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0198
        2088 198 0 0 48 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 3 3 48
        153 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3219 ordered_query0249
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2088_0262 :
    rowColumnCheck integerGrams directData pair2088 262 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0262
      48 48 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2088.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0262
        2088 262 0 0 48 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 4 48
        29 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3220 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2088_0325 :
    rowColumnCheck integerGrams directData pair2088 325 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0325
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0325
      48 48 5 5 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2088.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0325
        2088 325 0 0 48 5 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 5 48
        21 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3221 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2088_0387 :
    rowColumnCheck integerGrams directData pair2088 387 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0387
      48 48 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0387
        2088 387 0 0 48 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 6 48
        149 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3222 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_0448 :
    rowColumnCheck integerGrams directData pair2088 448 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0448
      48 48 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0448
        2088 448 0 0 48 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 7 48
        157 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3223 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_0508 :
    rowColumnCheck integerGrams directData pair2088 508 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0508
      48 48 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2088.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0508
        2088 508 0 0 48 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 8 8 48
        93 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3224 ordered_query0584
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2088_0567 :
    rowColumnCheck integerGrams directData pair2088 567 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0567
      48 48 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2088.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0567
        2088 567 0 0 48 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 9 9 48
        85 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3225 ordered_query0651
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2088_0625 :
    rowColumnCheck integerGrams directData pair2088 625 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0625
      48 48 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0625
        2088 625 0 0 48 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 10 10 48
        213 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3226 ordered_query0718
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_0682 :
    rowColumnCheck integerGrams directData pair2088 682 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0682
      48 48 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0682
        2088 682 0 0 48 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 11 11 48
        221 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3227 ordered_query0785
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_0738 :
    rowColumnCheck integerGrams directData pair2088 738 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0738
      48 48 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2088.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0738
        2088 738 0 0 48 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 12 12 48
        89 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3228 ordered_query0852
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2088_0793 :
    rowColumnCheck integerGrams directData pair2088 793 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0793
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0793
      48 48 13 13 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2088.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0793
        2088 793 0 0 48 13 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 13 13 48
        81 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3229 ordered_query0919
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2088_0847 :
    rowColumnCheck integerGrams directData pair2088 847 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0847
      48 48 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0847
        2088 847 0 0 48 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 14 14 48
        209 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3230 ordered_query0986
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_0900 :
    rowColumnCheck integerGrams directData pair2088 900 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0900
      48 48 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0900
        2088 900 0 0 48 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 15 15 48
        217 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3231 ordered_query1053
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_0952 :
    rowColumnCheck integerGrams directData pair2088 952 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair0952
      48 48 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2088.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair0952
        2088 952 0 0 48 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 16 16 48
        27 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3232 ordered_query1120
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2088_1003 :
    rowColumnCheck integerGrams directData pair2088 1003 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1003
      48 48 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2088.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1003
        2088 1003 0 0 48 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 17 48
        19 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3233 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2088_1053 :
    rowColumnCheck integerGrams directData pair2088 1053 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1053
      48 48 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1053
        2088 1053 0 0 48 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 18 18 48
        147 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3234 ordered_query1254
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_1102 :
    rowColumnCheck integerGrams directData pair2088 1102 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1102
      48 48 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1102
        2088 1102 0 0 48 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 19 19 48
        155 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3235 ordered_query1321
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_1150 :
    rowColumnCheck integerGrams directData pair2088 1150 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1150
      48 48 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2088.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1150
        2088 1150 0 0 48 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 20 20 48
        31 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3236 ordered_query1388
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2088_1197 :
    rowColumnCheck integerGrams directData pair2088 1197 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1197
      48 48 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2088.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1197
        2088 1197 0 0 48 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 21 21 48
        95 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3237 ordered_query1455
        mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2088_1243 :
    rowColumnCheck integerGrams directData pair2088 1243 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1243
      48 48 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2088.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1243
        2088 1243 0 0 48 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 22 22 48
        91 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3238 ordered_query1522
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2088_1288 :
    rowColumnCheck integerGrams directData pair2088 1288 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1288
      48 48 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2088.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1288
        2088 1288 0 0 48 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 23 48
        59 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3239 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2088_1332 :
    rowColumnCheck integerGrams directData pair2088 1332 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1332
      48 48 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2088.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1332
        2088 1332 0 0 48 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 24 48
        51 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3240 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2088_1375 :
    rowColumnCheck integerGrams directData pair2088 1375 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1375
      48 48 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1375
        2088 1375 0 0 48 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 25 48
        179 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3241 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_1417 :
    rowColumnCheck integerGrams directData pair2088 1417 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1417
      48 48 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1417
        2088 1417 0 0 48 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 26 26 48
        187 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3242 ordered_query1790
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_1458 :
    rowColumnCheck integerGrams directData pair2088 1458 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1458
      48 48 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2088.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1458
        2088 1458 0 0 48 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 27 27 48
        63 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3243 ordered_query1857
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2088_1498 :
    rowColumnCheck integerGrams directData pair2088 1498 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1498
      48 48 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2088.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1498
        2088 1498 0 0 48 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 28 28 48
        127 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3244 ordered_query1924
        mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2088_1537 :
    rowColumnCheck integerGrams directData pair2088 1537 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1537
      48 48 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2088.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1537
        2088 1537 0 0 48 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 29 29 48
        123 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3245 ordered_query1991
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2088_1575 :
    rowColumnCheck integerGrams directData pair2088 1575 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1575
      48 48 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2088.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1575
        2088 1575 0 0 48 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 30 30 48
        57 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3246 ordered_query2058
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2088_1612 :
    rowColumnCheck integerGrams directData pair2088 1612 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1612
      48 48 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2088.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1612
        2088 1612 0 0 48 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 31 31 48
        49 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3247 ordered_query2125
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2088_1648 :
    rowColumnCheck integerGrams directData pair2088 1648 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1648
      48 48 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1648
        2088 1648 0 0 48 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 32 32 48
        177 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3248 ordered_query2192
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_1683 :
    rowColumnCheck integerGrams directData pair2088 1683 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1683
      48 48 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1683
        2088 1683 0 0 48 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 33 33 48
        185 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3249 ordered_query2259
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
