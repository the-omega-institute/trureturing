/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch000.coefficient_2107_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2107_0000 :
    rowColumnCheck integerGrams directData pair2107 0 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0000
      49 49 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2107.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0000
        2107 0 0 0 49 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 0 49
        153 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2107_0067 :
    rowColumnCheck integerGrams directData pair2107 67 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0067
      49 49 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2107.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0067
        2107 67 0 0 49 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 1 49
        145 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2107_0133 :
    rowColumnCheck integerGrams directData pair2107 133 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0133
      49 49 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2107.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0133
        2107 133 0 0 49 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 2 49
        17 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3285 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2107_0198 :
    rowColumnCheck integerGrams directData pair2107 198 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0198
      49 49 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2107.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0198
        2107 198 0 0 49 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 3 49
        25 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2107_0262 :
    rowColumnCheck integerGrams directData pair2107 262 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0262
      49 49 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0262
        2107 262 0 0 49 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 4 49
        157 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3287 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_0325 :
    rowColumnCheck integerGrams directData pair2107 325 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0325
      49 49 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0325
        2107 325 0 0 49 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 5 49
        149 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0387 :
    rowColumnCheck integerGrams directData pair2107 387 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0387
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0387
      49 49 6 6 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0387
        2107 387 0 0 49 6 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 6 49
        21 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_0448 :
    rowColumnCheck integerGrams directData pair2107 448 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0448
      49 49 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0448
        2107 448 0 0 49 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 7 49
        29 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0508 :
    rowColumnCheck integerGrams directData pair2107 508 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0508
      49 49 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0508
        2107 508 0 0 49 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 8 49
        221 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3291 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_0567 :
    rowColumnCheck integerGrams directData pair2107 567 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0567
      49 49 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0567
        2107 567 0 0 49 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 9 49
        213 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3292 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0625 :
    rowColumnCheck integerGrams directData pair2107 625 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0625
      49 49 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0625
        2107 625 0 0 49 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 10 49
        85 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_0682 :
    rowColumnCheck integerGrams directData pair2107 682 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0682
      49 49 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0682
        2107 682 0 0 49 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 11 49
        93 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2107_0738 :
    rowColumnCheck integerGrams directData pair2107 738 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0738
      49 49 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0738
        2107 738 0 0 49 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 12 49
        217 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3295 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_0793 :
    rowColumnCheck integerGrams directData pair2107 793 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0793
      49 49 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0793
        2107 793 0 0 49 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 13 49
        209 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0847 :
    rowColumnCheck integerGrams directData pair2107 847 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0847
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0847
      49 49 14 14 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0847
        2107 847 0 0 49 14 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 14 49
        81 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_0900 :
    rowColumnCheck integerGrams directData pair2107 900 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0900
      49 49 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0900
        2107 900 0 0 49 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 15 49
        89 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3298 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_0952 :
    rowColumnCheck integerGrams directData pair2107 952 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair0952
      49 49 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair0952
        2107 952 0 0 49 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 16 49
        155 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3299 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_1003 :
    rowColumnCheck integerGrams directData pair2107 1003 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1003
      49 49 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1003
        2107 1003 0 0 49 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 17 49
        147 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1053 :
    rowColumnCheck integerGrams directData pair2107 1053 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1053
      49 49 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1053
        2107 1053 0 0 49 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 18 49
        19 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_1102 :
    rowColumnCheck integerGrams directData pair2107 1102 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1102
      49 49 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1102
        2107 1102 0 0 49 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 19 49
        27 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1150 :
    rowColumnCheck integerGrams directData pair2107 1150 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1150
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1150
      49 49 20 20 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1150
        2107 1150 0 0 49 20 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 20 20 49
        159 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3303 ordered_query1389
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1197 :
    rowColumnCheck integerGrams directData pair2107 1197 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1197
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1197
      49 49 21 21 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1197
        2107 1197 0 0 49 21 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 21 21 49
        223 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3304 ordered_query1456
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1243 :
    rowColumnCheck integerGrams directData pair2107 1243 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1243
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1243
      49 49 22 22 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1243
        2107 1243 0 0 49 22 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 22 22 49
        219 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3305 ordered_query1523
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1288 :
    rowColumnCheck integerGrams directData pair2107 1288 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1288
      49 49 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1288
        2107 1288 0 0 49 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 23 49
        187 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3306 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2107_1332 :
    rowColumnCheck integerGrams directData pair2107 1332 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1332
      49 49 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1332
        2107 1332 0 0 49 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 24 49
        179 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1375 :
    rowColumnCheck integerGrams directData pair2107 1375 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1375
      49 49 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1375
        2107 1375 0 0 49 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 25 49
        51 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_1417 :
    rowColumnCheck integerGrams directData pair2107 1417 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1417
      49 49 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1417
        2107 1417 0 0 49 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 26 49
        59 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1458 :
    rowColumnCheck integerGrams directData pair2107 1458 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1458
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1458
      49 49 27 27 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1458
        2107 1458 0 0 49 27 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 27 27 49
        191 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3310 ordered_query1858
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1498 :
    rowColumnCheck integerGrams directData pair2107 1498 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1498
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1498
      49 49 28 28 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1498
        2107 1498 0 0 49 28 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 28 28 49
        255 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3311 ordered_query1925
        mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1537 :
    rowColumnCheck integerGrams directData pair2107 1537 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1537
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1537
      49 49 29 29 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1537
        2107 1537 0 0 49 29 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 29 29 49
        251 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3312 ordered_query1992
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1575 :
    rowColumnCheck integerGrams directData pair2107 1575 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1575
      49 49 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2107.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1575
        2107 1575 0 0 49 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 30 49
        185 3 8 1 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3313 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0145 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2107_1612 :
    rowColumnCheck integerGrams directData pair2107 1612 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1612
      49 49 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1612
        2107 1612 0 0 49 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 31 49
        177 3 9 4 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1648 :
    rowColumnCheck integerGrams directData pair2107 1648 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1648
      49 49 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1648
        2107 1648 0 0 49 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 32 49
        49 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_1683 :
    rowColumnCheck integerGrams directData pair2107 1683 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1683
      49 49 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1683
        2107 1683 0 0 49 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 33 49
        57 3 9 4 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0166 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1717 :
    rowColumnCheck integerGrams directData pair2107 1717 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1717
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1717
      49 49 34 34 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1717
        2107 1717 0 0 49 34 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 34 34 49
        189 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3317 ordered_query2327
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1750 :
    rowColumnCheck integerGrams directData pair2107 1750 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1750
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1750
      49 49 35 35 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1750
        2107 1750 0 0 49 35 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 35 35 49
        253 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3318 ordered_query2394
        mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2107_1782 :
    rowColumnCheck integerGrams directData pair2107 1782 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1782
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1782
      49 49 36 36 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2107.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1782
        2107 1782 0 0 49 36 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 36 36 49
        249 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3319 ordered_query2461
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2107_1813 :
    rowColumnCheck integerGrams directData pair2107 1813 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1813
      49 49 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2107.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1813
        2107 1813 0 0 49 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 37 49
        152 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2107_1843 :
    rowColumnCheck integerGrams directData pair2107 1843 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1843
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1843
      49 49 38 38 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2107.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1843
        2107 1843 0 0 49 38 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 38 49
        144 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2107_1872 :
    rowColumnCheck integerGrams directData pair2107 1872 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1872
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1872
      49 49 39 39 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2107.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1872
        2107 1872 0 0 49 39 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 39 49
        16 1 22 32 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2107_1900 :
    rowColumnCheck integerGrams directData pair2107 1900 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1900
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1900
      49 49 40 40 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2107.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1900
        2107 1900 0 0 49 40 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 40 49
        24 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3323 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2107_1927 :
    rowColumnCheck integerGrams directData pair2107 1927 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1927
      49 49 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1927
        2107 1927 0 0 49 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 41 49
        156 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1953 :
    rowColumnCheck integerGrams directData pair2107 1953 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1953
      49 49 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1953
        2107 1953 0 0 49 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 42 49
        220 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_1978 :
    rowColumnCheck integerGrams directData pair2107 1978 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair1978
      49 49 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair1978
        2107 1978 0 0 49 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 43 49
        216 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2002 :
    rowColumnCheck integerGrams directData pair2107 2002 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2002
      49 49 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2002
        2107 2002 0 0 49 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 44 49
        154 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2025 :
    rowColumnCheck integerGrams directData pair2107 2025 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2025
      49 49 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2025
        2107 2025 0 0 49 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 45 49
        186 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2047 :
    rowColumnCheck integerGrams directData pair2107 2047 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2047
      49 49 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2047
        2107 2047 0 0 49 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 46 49
        184 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2068 :
    rowColumnCheck integerGrams directData pair2107 2068 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2068
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2068
      49 49 47 47 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2107.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2068
        2107 2068 0 0 49 47 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 47 49
        136 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2107_2088 :
    rowColumnCheck integerGrams directData pair2107 2088 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2088
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2088
      49 49 48 48 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2107.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2088
        2107 2088 0 0 49 48 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 48 49
        128 1 28 38 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3331 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2107_2107 :
    rowColumnCheck integerGrams directData pair2107 2107 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2107
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2107
      49 49 49 49 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2107.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2107
        2107 2107 0 0 49 49 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 49 49
        0 0 49 49 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3332 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2107_2125 :
    rowColumnCheck integerGrams directData pair2107 2125 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2125
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2125
      49 49 50 50 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2107.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2125
        2107 2125 0 0 49 50 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 50 49
        8 1 28 38 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3333 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2107_2142 :
    rowColumnCheck integerGrams directData pair2107 2142 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2142
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2142
      49 49 51 51 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2142
        2107 2142 0 0 49 51 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 51 49
        140 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3334 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_2158 :
    rowColumnCheck integerGrams directData pair2107 2158 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2158
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2158
      49 49 52 52 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2158
        2107 2158 0 0 49 52 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 52 52 49
        204 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3335 ordered_query3533
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_2173 :
    rowColumnCheck integerGrams directData pair2107 2173 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2173
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2173
      49 49 53 53 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2173
        2107 2173 0 0 49 53 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 53 53 49
        200 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3336 ordered_query3600
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_2187 :
    rowColumnCheck integerGrams directData pair2107 2187 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2187
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2187
      49 49 54 54 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2187
        2107 2187 0 0 49 54 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 54 49
        138 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3337 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_2200 :
    rowColumnCheck integerGrams directData pair2107 2200 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2200
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2200
      49 49 55 55 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2200
        2107 2200 0 0 49 55 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 55 49
        170 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3338 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_2212 :
    rowColumnCheck integerGrams directData pair2107 2212 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2212
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2212
      49 49 56 56 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2107.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2212
        2107 2212 0 0 49 56 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 56 49
        168 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3339 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2107_2223 :
    rowColumnCheck integerGrams directData pair2107 2223 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2223
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2223
      49 49 57 57 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2107.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2223
        2107 2223 0 0 49 57 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 57 49
        137 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2107_2233 :
    rowColumnCheck integerGrams directData pair2107 2233 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2233
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2233
      49 49 58 58 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2107.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2233
        2107 2233 0 0 49 58 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 58 49
        129 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3341 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2107_2242 :
    rowColumnCheck integerGrams directData pair2107 2242 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2242
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2242
      49 49 59 59 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2107.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2242
        2107 2242 0 0 49 59 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 59 49
        1 1 22 32 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2107_2250 :
    rowColumnCheck integerGrams directData pair2107 2250 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2250
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2250
      49 49 60 60 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2107.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2250
        2107 2250 0 0 49 60 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 60 49
        9 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3343 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2107_2257 :
    rowColumnCheck integerGrams directData pair2107 2257 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2257
      49 49 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2257
        2107 2257 0 0 49 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 61 49
        141 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3344 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2263 :
    rowColumnCheck integerGrams directData pair2107 2263 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2263
      49 49 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2263
        2107 2263 0 0 49 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 62 62 49
        205 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3345 ordered_query4203
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2268 :
    rowColumnCheck integerGrams directData pair2107 2268 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2268
      49 49 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2268
        2107 2268 0 0 49 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 63 49
        201 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3346 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2272 :
    rowColumnCheck integerGrams directData pair2107 2272 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2272
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2272
      49 49 64 64 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2272
        2107 2272 0 0 49 64 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 64 49
        139 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3347 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2275 :
    rowColumnCheck integerGrams directData pair2107 2275 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2275
      49 49 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2275
        2107 2275 0 0 49 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 65 49
        171 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2107_2277 :
    rowColumnCheck integerGrams directData pair2107 2277 = true := by
  apply row_decoded_column integerGrams directData pair2107 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2107 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2107 pair2277
      49 49 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query2107.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2107 pair2277
        2107 2277 0 0 49 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2107 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 66 49
        169 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3349 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2108_0001 :
    rowColumnCheck integerGrams directData pair2108 1 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0001
      49 50 0 1 0
      0 0 0 0
      pair_query2108.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0001
        2108 1 8 1 18 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 1 50
        153 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 0 50
        145 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query0050
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 0 1 49
        145 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3350 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 0 49
        153 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_0134 :
    rowColumnCheck integerGrams directData pair2108 134 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0134
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0134
      49 50 2 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2108.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0134
        2108 134 8 1 18 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 3 50
        17 1 12 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3285 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 2 50
        25 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3286 ordered_query0184
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 2 3 49
        25 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3352 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 2 49
        17 1 13 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3353 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0522 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2108_0263 :
    rowColumnCheck integerGrams directData pair2108 263 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0263
      49 50 4 5 0
      0 0 0 0
      pair_query2108.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0263
        2108 263 8 1 18 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 5 50
        157 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query0385
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 4 50
        149 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query0318
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 4 5 49
        149 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3354 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 5 4 49
        157 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3355 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_0388 :
    rowColumnCheck integerGrams directData pair2108 388 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0388
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0388
      49 50 6 7 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0388
        2108 388 8 1 18 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 7 50
        21 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 6 50
        29 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3290 ordered_query0452
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 6 7 49
        29 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3356 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 6 49
        21 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3357 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_0509 :
    rowColumnCheck integerGrams directData pair2108 509 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0509
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0509
      49 50 8 9 0
      0 0 0 0
      pair_query2108.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0509
        2108 509 8 1 18 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 9 50
        221 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query0653
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 8 50
        213 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3292 ordered_query0586
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 8 9 49
        213 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3358 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 9 8 49
        221 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3359 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2108_0626 :
    rowColumnCheck integerGrams directData pair2108 626 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0626
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0626
      49 50 10 11 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0626
        2108 626 8 1 18 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 11 50
        85 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 10 50
        93 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0720
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 10 11 49
        93 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3360 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 10 49
        85 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3361 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_0739 :
    rowColumnCheck integerGrams directData pair2108 739 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0739
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0739
      49 50 12 13 0
      0 0 0 0
      pair_query2108.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0739
        2108 739 8 1 18 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 13 50
        217 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query0921
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 12 50
        209 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query0854
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 12 13 49
        209 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3362 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 13 12 49
        217 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3363 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_0848 :
    rowColumnCheck integerGrams directData pair2108 848 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0848
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0848
      49 50 14 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0848
        2108 848 8 1 18 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 15 50
        81 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 14 50
        89 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3298 ordered_query0988
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 14 15 49
        89 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3364 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 14 49
        81 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3365 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_0953 :
    rowColumnCheck integerGrams directData pair2108 953 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair0953
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair0953
      49 50 16 17 0
      0 0 0 0
      pair_query2108.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair0953
        2108 953 8 1 18 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 17 50
        155 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query1189
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 16 50
        147 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query1122
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 16 17 49
        147 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3366 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 17 16 49
        155 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3367 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_1054 :
    rowColumnCheck integerGrams directData pair2108 1054 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1054
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1054
      49 50 18 19 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1054
        2108 1054 8 1 18 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 19 50
        19 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 18 50
        27 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3302 ordered_query1256
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 18 19 49
        27 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3368 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 18 49
        19 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3369 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_1289 :
    rowColumnCheck integerGrams directData pair2108 1289 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1289
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1289
      49 50 23 24 0
      0 0 0 0
      pair_query2108.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1289
        2108 1289 8 1 18 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 24 50
        187 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 23 50
        179 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 24 49
        179 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 23 49
        187 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_1376 :
    rowColumnCheck integerGrams directData pair2108 1376 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1376
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1376
      49 50 25 26 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1376
        2108 1376 8 1 18 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 26 50
        51 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 25 50
        59 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3309 ordered_query1725
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 25 26 49
        59 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3375 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 25 49
        51 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3376 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_1576 :
    rowColumnCheck integerGrams directData pair2108 1576 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1576
      49 50 30 31 0
      0 0 0 0
      pair_query2108.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1576
        2108 1576 8 1 18 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 31 50
        185 3 8 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query2127
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 30 50
        177 3 9 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query2060
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 30 31 49
        177 3 8 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3380 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 31 30 49
        185 3 10 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3381 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_1649 :
    rowColumnCheck integerGrams directData pair2108 1649 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1649
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1649
      49 50 32 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2108.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1649
        2108 1649 8 1 18 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 33 50
        49 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 32 50
        57 3 9 3 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3316 ordered_query2194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 32 33 49
        57 3 10 4 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3382 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 32 49
        49 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3383 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2108_1814 :
    rowColumnCheck integerGrams directData pair2108 1814 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1814
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1814
      49 50 37 38 0
      0 0 0 0
      pair_query2108.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1814
        2108 1814 8 1 18 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 38 50
        152 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 37 50
        144 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 38 49
        144 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 37 49
        152 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_1873 :
    rowColumnCheck integerGrams directData pair2108 1873 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair1873
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair1873
      49 50 39 40 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2108.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair1873
        2108 1873 8 1 18 17 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 40 50
        16 1 22 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 39 50
        24 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3323 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 40 49
        24 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3389 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 39 49
        16 1 23 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0952 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2108_2069 :
    rowColumnCheck integerGrams directData pair2108 2069 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair2069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair2069
      49 50 47 48 0
      0 0 0 0
      pair_query2108.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair2069
        2108 2069 8 1 18 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 48 50
        136 1 18 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 47 50
        128 1 28 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 48 49
        128 1 18 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3397 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 47 49
        136 1 38 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1528 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2108_2108 :
    rowColumnCheck integerGrams directData pair2108 2108 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair2108
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair2108
      49 50 49 50 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2108.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair2108
        2108 2108 8 1 18 18 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 50 50
        0 0 49 50 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 49 50
        8 1 28 28 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 50 49
        8 1 38 38 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3399 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 49 49
        0 0 50 49 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3399 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2108_2224 :
    rowColumnCheck integerGrams directData pair2108 2224 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair2224
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair2224
      49 50 57 58 0
      0 0 0 0
      pair_query2108.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair2224
        2108 2224 8 1 18 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 58 50
        137 2 21 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 57 50
        129 2 22 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 58 49
        129 2 21 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 57 49
        137 2 23 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3408 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2108_2243 :
    rowColumnCheck integerGrams directData pair2108 2243 = true := by
  apply row_decoded_column integerGrams directData pair2108 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2108 pair2243
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2108 pair2243
      49 50 59 60 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2108.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2108 pair2243
        2108 2243 8 1 18 19 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2108 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 60 50
        1 1 22 33 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 59 50
        9 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3343 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 60 49
        9 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3409 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 59 49
        1 1 23 32 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0952 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2109_0006 :
    rowColumnCheck integerGrams directData pair2109 6 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair0006
    6 pair_query0006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0006
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair0006
      49 51 0 6 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2109.permutations pair_query0006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair0006
        2109 6 140 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0006
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 6 51
        153 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 0 51
        21 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 6 49
        21 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 0 49
        153 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3423 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2109_0073 :
    rowColumnCheck integerGrams directData pair2109 73 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair0073
    73 pair_query0073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair0073
      49 51 1 7 0
      0 0 0 0
      pair_query2109.permutations pair_query0073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair0073
        2109 73 140 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0073
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 7 51
        145 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 1 51
        29 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query0118
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 1 7 49
        29 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3418 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 1 49
        145 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3424 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2109_0135 :
    rowColumnCheck integerGrams directData pair2109 135 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair0135
    135 pair_query0135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0135
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair0135
      49 51 2 4 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2109.permutations pair_query0135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair0135
        2109 135 140 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0135
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 4 51
        17 1 12 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 2 51
        157 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3287 ordered_query0185
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 2 4 49
        157 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3419 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 2 49
        17 1 14 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3421 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0562 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2109_0200 :
    rowColumnCheck integerGrams directData pair2109 200 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair0200
    200 pair_query0200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0200
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair0200
      49 51 3 5 0
      0 0 0 0
      pair_query2109.permutations pair_query0200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair0200
        2109 200 140 2 6 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0200
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 5 51
        25 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query0386
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 3 51
        149 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query0252
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 3 5 49
        149 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3420 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 5 3 49
        25 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3422 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2109_0514 :
    rowColumnCheck integerGrams directData pair2109 514 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair0514
    514 pair_query0514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0514
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair0514
      49 51 8 14 0
      0 0 0 0
      pair_query2109.permutations pair_query0514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair0514
        2109 514 140 2 6 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0514
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 14 51
        221 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query0989
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 8 51
        81 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 14 49
        81 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3425 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 14 8 49
        221 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3431 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2109_0573 :
    rowColumnCheck integerGrams directData pair2109 573 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair0573
    573 pair_query0573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0573
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair0573
      49 51 9 15 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2109.permutations pair_query0573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair0573
        2109 573 140 2 6 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0573
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 15 51
        213 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3292 ordered_query1056
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 9 51
        89 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3298 ordered_query0654
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 9 15 49
        89 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3426 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 15 9 49
        213 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3432 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2109_0627 :
    rowColumnCheck integerGrams directData pair2109 627 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair0627
    627 pair_query0627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0627
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair0627
      49 51 10 12 0
      0 0 0 0
      pair_query2109.permutations pair_query0627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair0627
        2109 627 140 2 6 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0627
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 12 51
        85 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0855
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 10 51
        217 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query0721
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 10 12 49
        217 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3427 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 12 10 49
        85 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3429 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2109_0684 :
    rowColumnCheck integerGrams directData pair2109 684 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair0684
    684 pair_query0684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0684
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair0684
      49 51 11 13 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2109.permutations pair_query0684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair0684
        2109 684 140 2 6 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0684
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 13 51
        93 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0922
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 11 51
        209 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3296 ordered_query0788
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 11 13 49
        209 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3428 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 13 11 49
        93 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3430 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2109_1055 :
    rowColumnCheck integerGrams directData pair2109 1055 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair1055
    1055 pair_query1055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair1055
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair1055
      49 51 18 20 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2109.permutations pair_query1055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair1055
        2109 1055 140 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query1055
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 20 51
        19 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 20 18 51
        159 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3303 ordered_query1257
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 18 20 49
        159 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3435 ordered_query1389
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 18 49
        19 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3437 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2109_1377 :
    rowColumnCheck integerGrams directData pair2109 1377 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair1377
    1377 pair_query1377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair1377
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair1377
      49 51 25 27 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2109.permutations pair_query1377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair1377
        2109 1377 140 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query1377
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 27 51
        51 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 27 25 51
        191 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3310 ordered_query1726
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 25 27 49
        191 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3442 ordered_query1858
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 25 49
        51 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3444 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2109_1650 :
    rowColumnCheck integerGrams directData pair2109 1650 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair1650
    1650 pair_query1650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair1650
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair1650
      49 51 32 34 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2109.permutations pair_query1650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair1650
        2109 1650 140 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query1650
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 34 51
        49 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2329
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 34 32 51
        189 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3317 ordered_query2195
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 32 34 49
        189 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3449 ordered_query2327
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 34 32 49
        49 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3451 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2109_1874 :
    rowColumnCheck integerGrams directData pair2109 1874 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair1874
    1874 pair_query1874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair1874
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair1874
      49 51 39 41 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2109.permutations pair_query1874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair1874
        2109 1874 140 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query1874
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 41 51
        16 1 22 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 39 51
        156 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3324 ordered_query2664
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 39 41 49
        156 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3456 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 39 49
        16 1 24 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3458 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0992 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2109_2109 :
    rowColumnCheck integerGrams directData pair2109 2109 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair2109
    2109 pair_query2109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair2109
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair2109
      49 51 49 51 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2109.permutations pair_query2109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair2109
        2109 2109 140 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query2109
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 51 51
        0 0 49 51 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 49 51
        140 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3334 ordered_query3334
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 49 51 49
        140 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3466 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 49 49
        0 0 51 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3466 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2109_2244 :
    rowColumnCheck integerGrams directData pair2109 2244 = true := by
  apply row_decoded_column integerGrams directData pair2109 pair2244
    2244 pair_query2244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair2244
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2109 pair2244
      49 51 59 61 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2109.permutations pair_query2244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2109 pair2244
        2109 2244 140 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2109 pair_query2244
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 61 51
        1 1 22 34 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 59 51
        141 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3344 ordered_query4004
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 59 61 49
        141 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3476 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 59 49
        1 1 24 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3478 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0992 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2110_0010 :
    rowColumnCheck integerGrams directData pair2110 10 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair0010
    10 pair_query0010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0010
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair0010
      49 52 0 10 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2110.permutations pair_query0010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair0010
        2110 10 204 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0010
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 10 52
        153 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 0 52
        85 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 10 49
        85 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3484 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 0 49
        153 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3494 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2110_0077 :
    rowColumnCheck integerGrams directData pair2110 77 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair0077
    77 pair_query0077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair0077
      49 52 1 11 0
      0 0 0 0
      pair_query2110.permutations pair_query0077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair0077
        2110 77 204 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0077
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 11 52
        145 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 1 52
        93 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0119
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 1 11 49
        93 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3485 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 1 49
        145 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3495 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2110_0139 :
    rowColumnCheck integerGrams directData pair2110 139 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair0139
    139 pair_query0139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0139
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair0139
      49 52 2 8 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2110.permutations pair_query0139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair0139
        2110 139 204 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0139
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 8 52
        17 1 12 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 2 52
        221 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3291 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 8 49
        221 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3486 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 2 49
        17 1 15 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3492 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0602 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2110_0204 :
    rowColumnCheck integerGrams directData pair2110 204 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair0204
    204 pair_query0204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair0204
      49 52 3 9 0
      0 0 0 0
      pair_query2110.permutations pair_query0204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair0204
        2110 204 204 2 6 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0204
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 9 52
        25 2 18 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 3 52
        213 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3292 ordered_query0253
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 3 9 49
        213 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3487 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 3 49
        25 2 12 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3493 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2110_0272 :
    rowColumnCheck integerGrams directData pair2110 272 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair0272
    272 pair_query0272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0272
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair0272
      49 52 4 14 0
      0 0 0 0
      pair_query2110.permutations pair_query0272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair0272
        2110 272 204 2 6 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0272
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 14 52
        157 3 8 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 4 52
        81 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 14 49
        81 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3488 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 4 49
        157 3 12 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2110_0335 :
    rowColumnCheck integerGrams directData pair2110 335 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair0335
    335 pair_query0335.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0335
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair0335
      49 52 5 15 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2110.permutations pair_query0335.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair0335
        2110 335 204 2 6 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0335
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 15 52
        149 3 9 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3288 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 5 52
        89 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3298 ordered_query0387
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 5 15 49
        89 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3489 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 5 49
        149 3 12 4 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3499 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2110_0393 :
    rowColumnCheck integerGrams directData pair2110 393 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair0393
    393 pair_query0393.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0393
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair0393
      49 52 6 12 0
      0 0 0 0
      pair_query2110.permutations pair_query0393.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair0393
        2110 393 204 2 6 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0393
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 12 52
        21 2 12 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 6 52
        217 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 12 49
        217 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3490 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 6 49
        21 2 18 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2110_0454 :
    rowColumnCheck integerGrams directData pair2110 454 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair0454
    454 pair_query0454.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0454
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair0454
      49 52 7 13 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2110.permutations pair_query0454.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair0454
        2110 454 204 2 6 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0454
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 13 52
        29 3 9 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query0923
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 7 52
        209 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query0521
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 7 13 49
        209 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3491 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 13 7 49
        29 3 12 4 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3497 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2110_1056 :
    rowColumnCheck integerGrams directData pair2110 1056 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair1056
    1056 pair_query1056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair1056
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair1056
      49 52 18 21 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2110.permutations pair_query1056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair1056
        2110 1056 204 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query1056
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 21 52
        19 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 21 18 52
        223 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3304 ordered_query1258
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 18 21 49
        223 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3502 ordered_query1456
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 18 49
        19 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3505 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2110_1378 :
    rowColumnCheck integerGrams directData pair2110 1378 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair1378
    1378 pair_query1378.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair1378
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair1378
      49 52 25 28 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2110.permutations pair_query1378.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair1378
        2110 1378 204 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query1378
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 28 52
        51 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 28 25 52
        255 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3311 ordered_query1727
        mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 25 28 49
        255 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3509 ordered_query1925
        mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 25 49
        51 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3512 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2110_1651 :
    rowColumnCheck integerGrams directData pair2110 1651 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair1651
    1651 pair_query1651.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair1651
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair1651
      49 52 32 35 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2110.permutations pair_query1651.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair1651
        2110 1651 204 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query1651
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 35 52
        49 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2397
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 35 32 52
        253 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3318 ordered_query2196
        mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 32 35 49
        253 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3516 ordered_query2394
        mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 35 32 49
        49 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3519 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2110_1875 :
    rowColumnCheck integerGrams directData pair2110 1875 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair1875
    1875 pair_query1875.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair1875
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair1875
      49 52 39 42 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2110.permutations pair_query1875.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair1875
        2110 1875 204 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query1875
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 42 52
        16 1 22 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0915 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 39 52
        220 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3325 ordered_query2665
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 39 42 49
        220 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3523 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 39 49
        16 1 25 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3526 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1032 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2110_2110 :
    rowColumnCheck integerGrams directData pair2110 2110 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair2110
    2110 pair_query2110.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair2110
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair2110
      49 52 49 52 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2110.permutations pair_query2110.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair2110
        2110 2110 204 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query2110
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 52 52
        0 0 49 52 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 52 49 52
        204 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3335 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 52 49
        204 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3533 ordered_query3533
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 49 49
        0 0 52 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3533 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2110_2245 :
    rowColumnCheck integerGrams directData pair2110 2245 = true := by
  apply row_decoded_column integerGrams directData pair2110 pair2245
    2245 pair_query2245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair2245
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2110 pair2245
      49 52 59 62 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2110.permutations pair_query2245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2110 pair2245
        2110 2245 204 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2110 pair_query2245
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 62 52
        1 1 22 35 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0915 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 62 59 52
        205 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3345 ordered_query4005
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 59 62 49
        205 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3543 ordered_query4203
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 59 49
        1 1 25 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3546 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1032 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2111_0014 :
    rowColumnCheck integerGrams directData pair2111 14 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair0014
    14 pair_query0014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0014
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair0014
      49 53 0 14 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2111.permutations pair_query0014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair0014
        2111 14 200 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0014
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 14 53
        153 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 0 53
        81 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 14 49
        81 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3551 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 0 49
        153 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3565 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2111_0081 :
    rowColumnCheck integerGrams directData pair2111 81 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair0081
    81 pair_query0081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair0081
      49 53 1 15 0
      0 0 0 0
      pair_query2111.permutations pair_query0081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair0081
        2111 81 200 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0081
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 15 53
        145 2 18 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query1058
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 1 53
        89 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3298 ordered_query0120
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 1 15 49
        89 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3552 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 15 1 49
        145 2 13 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3566 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2111_0143 :
    rowColumnCheck integerGrams directData pair2111 143 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair0143
    143 pair_query0143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0143
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair0143
      49 53 2 12 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2111.permutations pair_query0143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair0143
        2111 143 200 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0143
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 12 53
        17 1 12 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 2 53
        217 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3295 ordered_query0187
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 2 12 49
        217 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3553 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 2 49
        17 1 16 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0642 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2111_0208 :
    rowColumnCheck integerGrams directData pair2111 208 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair0208
    208 pair_query0208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0208
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair0208
      49 53 3 13 0
      0 0 0 0
      pair_query2111.permutations pair_query0208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair0208
        2111 208 200 2 6 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0208
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 13 53
        25 2 18 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query0924
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 3 53
        209 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query0254
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 3 13 49
        209 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3554 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 13 3 49
        25 2 13 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3564 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2111_0268 :
    rowColumnCheck integerGrams directData pair2111 268 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair0268
    268 pair_query0268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0268
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair0268
      49 53 4 10 0
      0 0 0 0
      pair_query2111.permutations pair_query0268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair0268
        2111 268 200 2 6 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0268
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 10 53
        157 3 8 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 4 53
        85 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 10 49
        85 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3555 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 4 49
        157 3 13 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3561 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2111_0331 :
    rowColumnCheck integerGrams directData pair2111 331 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair0331
    331 pair_query0331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0331
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair0331
      49 53 5 11 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2111.permutations pair_query0331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair0331
        2111 331 200 2 6 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0331
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 11 53
        149 3 9 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 5 53
        93 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0388
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 5 11 49
        93 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3556 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 5 49
        149 3 13 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3562 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2111_0389 :
    rowColumnCheck integerGrams directData pair2111 389 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair0389
    389 pair_query0389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0389
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair0389
      49 53 6 8 0
      0 0 0 0
      pair_query2111.permutations pair_query0389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair0389
        2111 389 200 2 6 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0389
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 8 53
        21 2 12 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 6 53
        221 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query0455
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 6 8 49
        221 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3557 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 6 49
        21 2 19 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2111_0450 :
    rowColumnCheck integerGrams directData pair2111 450 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair0450
    450 pair_query0450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0450
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair0450
      49 53 7 9 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2111.permutations pair_query0450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair0450
        2111 450 200 2 6 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0450
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 9 53
        29 3 9 5 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3290 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 7 53
        213 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3292 ordered_query0522
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 7 9 49
        213 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3558 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 7 49
        29 3 13 4 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3560 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2111_1057 :
    rowColumnCheck integerGrams directData pair2111 1057 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair1057
    1057 pair_query1057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1057
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair1057
      49 53 18 22 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2111.permutations pair_query1057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair1057
        2111 1057 200 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query1057
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 22 53
        19 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 22 18 53
        219 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3305 ordered_query1259
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 18 22 49
        219 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3569 ordered_query1523
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 18 49
        19 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3573 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2111_1379 :
    rowColumnCheck integerGrams directData pair2111 1379 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair1379
    1379 pair_query1379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1379
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair1379
      49 53 25 29 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2111.permutations pair_query1379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair1379
        2111 1379 200 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query1379
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 29 53
        51 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 29 25 53
        251 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3312 ordered_query1728
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 25 29 49
        251 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3576 ordered_query1992
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 25 49
        51 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3580 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2111_1652 :
    rowColumnCheck integerGrams directData pair2111 1652 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair1652
    1652 pair_query1652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1652
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair1652
      49 53 32 36 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2111.permutations pair_query1652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair1652
        2111 1652 200 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query1652
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 36 53
        49 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 36 32 53
        249 4 3 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3319 ordered_query2197
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 32 36 49
        249 4 4 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3583 ordered_query2461
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 32 49
        49 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3587 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2111_1876 :
    rowColumnCheck integerGrams directData pair2111 1876 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair1876
    1876 pair_query1876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1876
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair1876
      49 53 39 43 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2111.permutations pair_query1876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair1876
        2111 1876 200 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query1876
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 43 53
        16 1 22 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 39 53
        216 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3326 ordered_query2666
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 39 43 49
        216 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3590 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 39 49
        16 1 26 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3594 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1072 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2111_2111 :
    rowColumnCheck integerGrams directData pair2111 2111 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair2111
    2111 pair_query2111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair2111
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair2111
      49 53 49 53 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2111.permutations pair_query2111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair2111
        2111 2111 200 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query2111
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 53 53
        0 0 49 53 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 53 49 53
        200 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3336 ordered_query3336
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 49 53 49
        200 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3600 ordered_query3600
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 49 49
        0 0 53 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3600 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2111_2246 :
    rowColumnCheck integerGrams directData pair2111 2246 = true := by
  apply row_decoded_column integerGrams directData pair2111 pair2246
    2246 pair_query2246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair2246
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2111 pair2246
      49 53 59 63 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2111.permutations pair_query2246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2111 pair2246
        2111 2246 200 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2111 pair_query2246
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 63 53
        1 1 22 36 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 59 53
        201 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3346 ordered_query4006
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 59 63 49
        201 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3610 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 59 49
        1 1 26 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3614 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1072 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2112_0018 :
    rowColumnCheck integerGrams directData pair2112 18 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0018
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0018
      49 54 0 18 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2112.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0018
        2112 18 138 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 18 54
        153 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 0 54
        19 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 18 49
        19 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3618 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 0 49
        153 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3636 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2112_0085 :
    rowColumnCheck integerGrams directData pair2112 85 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0085
    85 pair_query0085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0085
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0085
      49 54 1 19 0
      0 0 0 0
      pair_query2112.permutations pair_query0085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0085
        2112 85 138 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0085
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 19 54
        145 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 1 54
        27 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 19 49
        27 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3619 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 1 49
        145 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2112_0147 :
    rowColumnCheck integerGrams directData pair2112 147 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0147
    147 pair_query0147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0147
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0147
      49 54 2 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2112.permutations pair_query0147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0147
        2112 147 138 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0147
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 16 54
        17 1 12 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 2 54
        155 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3299 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 16 49
        155 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3620 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 2 49
        17 1 17 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0682 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2112_0212 :
    rowColumnCheck integerGrams directData pair2112 212 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0212
    212 pair_query0212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0212
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0212
      49 54 3 17 0
      0 0 0 0
      pair_query2112.permutations pair_query0212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0212
        2112 212 138 2 6 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0212
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 17 54
        25 2 18 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 3 54
        147 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 17 49
        147 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 3 49
        25 2 14 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2112_0401 :
    rowColumnCheck integerGrams directData pair2112 401 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0401
    401 pair_query0401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0401
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0401
      49 54 6 20 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2112.permutations pair_query0401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0401
        2112 401 138 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0401
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 20 54
        21 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 20 6 54
        159 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3303 ordered_query0456
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 6 20 49
        159 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3624 ordered_query1389
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 6 49
        21 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3638 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2112_0636 :
    rowColumnCheck integerGrams directData pair2112 636 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0636
    636 pair_query0636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0636
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0636
      49 54 10 21 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2112.permutations pair_query0636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0636
        2112 636 138 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0636
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 21 54
        85 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 21 10 54
        223 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3304 ordered_query0724
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 10 21 49
        223 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3628 ordered_query1456
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 10 49
        85 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3639 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2112_0855 :
    rowColumnCheck integerGrams directData pair2112 855 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair0855
    855 pair_query0855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0855
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair0855
      49 54 14 22 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2112.permutations pair_query0855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair0855
        2112 855 138 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0855
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 22 54
        81 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 22 14 54
        219 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3305 ordered_query0992
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 14 22 49
        219 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3632 ordered_query1523
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 14 49
        81 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3640 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2112_1297 :
    rowColumnCheck integerGrams directData pair2112 1297 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1297
    1297 pair_query1297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1297
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1297
      49 54 23 32 0
      0 0 0 0
      pair_query2112.permutations pair_query1297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1297
        2112 1297 138 2 6 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1297
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 32 54
        187 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 23 54
        49 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 32 49
        49 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 23 49
        187 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2112_1341 :
    rowColumnCheck integerGrams directData pair2112 1341 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1341
    1341 pair_query1341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1341
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1341
      49 54 24 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2112.permutations pair_query1341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1341
        2112 1341 138 2 6 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1341
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 33 54
        179 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 24 54
        57 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query1662
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 24 33 49
        57 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3642 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 24 49
        179 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2112_1380 :
    rowColumnCheck integerGrams directData pair2112 1380 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1380
    1380 pair_query1380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1380
      49 54 25 30 0
      0 0 0 0
      pair_query2112.permutations pair_query1380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1380
        2112 1380 138 2 6 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1380
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 30 54
        51 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 25 54
        185 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 30 49
        185 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3643 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 25 49
        51 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2112_1422 :
    rowColumnCheck integerGrams directData pair2112 1422 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1422
    1422 pair_query1422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1422
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1422
      49 54 26 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2112.permutations pair_query1422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1422
        2112 1422 138 2 6 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1422
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 31 54
        59 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3309 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 26 54
        177 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3314 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 31 49
        177 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3644 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 26 49
        59 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3649 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2112_1877 :
    rowColumnCheck integerGrams directData pair2112 1877 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair1877
    1877 pair_query1877.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1877
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair1877
      49 54 39 44 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2112.permutations pair_query1877.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair1877
        2112 1877 138 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1877
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 44 54
        16 1 22 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 39 54
        154 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3327 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 44 49
        154 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3657 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 39 49
        16 1 27 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1112 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2112_2112 :
    rowColumnCheck integerGrams directData pair2112 2112 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair2112
    2112 pair_query2112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair2112
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair2112
      49 54 49 54 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2112.permutations pair_query2112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair2112
        2112 2112 138 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query2112
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 54 54
        0 0 49 54 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 49 54
        138 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3337 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 54 49
        138 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 49 49
        0 0 54 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3667 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2112_2247 :
    rowColumnCheck integerGrams directData pair2112 2247 = true := by
  apply row_decoded_column integerGrams directData pair2112 pair2247
    2247 pair_query2247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair2247
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2112 pair2247
      49 54 59 64 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2112.permutations pair_query2247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2112 pair2247
        2112 2247 138 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2112 pair_query2247
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 64 54
        1 1 22 37 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 59 54
        139 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3347 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 64 49
        139 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3677 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 59 49
        1 1 27 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3682 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1112 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2113_0025 :
    rowColumnCheck integerGrams directData pair2113 25 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0025
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0025
      49 55 0 25 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2113.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0025
        2113 25 170 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 25 55
        153 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 0 55
        51 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 25 49
        51 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3685 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 0 49
        153 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3710 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2113_0092 :
    rowColumnCheck integerGrams directData pair2113 92 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0092
      49 55 1 26 0
      0 0 0 0
      pair_query2113.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0092
        2113 92 170 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 26 55
        145 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 1 55
        59 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 26 49
        59 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 1 49
        145 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2113_0154 :
    rowColumnCheck integerGrams directData pair2113 154 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0154
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0154
      49 55 2 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2113.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0154
        2113 154 170 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 23 55
        17 1 12 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 2 55
        187 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3306 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 23 49
        187 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3687 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 2 49
        17 1 18 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0722 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2113_0219 :
    rowColumnCheck integerGrams directData pair2113 219 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0219
    219 pair_query0219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0219
      49 55 3 24 0
      0 0 0 0
      pair_query2113.permutations pair_query0219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0219
        2113 219 170 2 6 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0219
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 24 55
        25 2 18 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 3 55
        179 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 24 49
        179 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3688 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 3 49
        25 2 15 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2113_0408 :
    rowColumnCheck integerGrams directData pair2113 408 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0408
    408 pair_query0408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0408
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0408
      49 55 6 27 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2113.permutations pair_query0408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0408
        2113 408 170 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0408
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 27 55
        21 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 27 6 55
        191 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3310 ordered_query0457
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 6 27 49
        191 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3691 ordered_query1858
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 6 49
        21 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3712 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2113_0643 :
    rowColumnCheck integerGrams directData pair2113 643 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0643
    643 pair_query0643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0643
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0643
      49 55 10 28 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2113.permutations pair_query0643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0643
        2113 643 170 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0643
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 28 55
        85 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 28 10 55
        255 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3311 ordered_query0725
        mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 10 28 49
        255 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3695 ordered_query1925
        mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 10 49
        85 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3713 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2113_0862 :
    rowColumnCheck integerGrams directData pair2113 862 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0862
    862 pair_query0862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0862
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0862
      49 55 14 29 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2113.permutations pair_query0862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0862
        2113 862 170 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0862
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 29 55
        81 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 29 14 55
        251 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3312 ordered_query0993
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 14 29 49
        251 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3699 ordered_query1992
        mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 14 49
        81 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3714 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2113_0968 :
    rowColumnCheck integerGrams directData pair2113 968 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair0968
    968 pair_query0968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0968
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair0968
      49 55 16 32 0
      0 0 0 0
      pair_query2113.permutations pair_query0968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair0968
        2113 968 170 2 6 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0968
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 32 55
        155 3 8 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query2199
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 16 55
        49 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 32 49
        49 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3701 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 32 16 49
        155 3 12 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3717 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2113_1019 :
    rowColumnCheck integerGrams directData pair2113 1019 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair1019
    1019 pair_query1019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair1019
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair1019
      49 55 17 33 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2113.permutations pair_query1019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair1019
        2113 1019 170 2 6 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query1019
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 33 55
        147 3 9 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3300 ordered_query2266
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 17 55
        57 3 9 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3316 ordered_query1194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 17 33 49
        57 3 12 4 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3702 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 33 17 49
        147 3 12 4 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3718 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2113_1065 :
    rowColumnCheck integerGrams directData pair2113 1065 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair1065
    1065 pair_query1065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair1065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair1065
      49 55 18 30 0
      0 0 0 0
      pair_query2113.permutations pair_query1065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair1065
        2113 1065 170 2 6 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query1065
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 30 55
        19 2 12 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 18 55
        185 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query1261
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 18 30 49
        185 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3703 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 18 49
        19 2 18 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2113_1114 :
    rowColumnCheck integerGrams directData pair2113 1114 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair1114
    1114 pair_query1114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair1114
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair1114
      49 55 19 31 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2113.permutations pair_query1114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair1114
        2113 1114 170 2 6 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query1114
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 31 55
        27 3 9 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query2132
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 19 55
        177 3 9 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query1328
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 19 31 49
        177 3 12 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3704 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 31 19 49
        27 3 12 4 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3716 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0220 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2113_1878 :
    rowColumnCheck integerGrams directData pair2113 1878 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair1878
    1878 pair_query1878.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair1878
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair1878
      49 55 39 45 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2113.permutations pair_query1878.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair1878
        2113 1878 170 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query1878
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 45 55
        16 1 22 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0918 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 39 55
        186 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3328 ordered_query2668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 39 45 49
        186 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3724 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 39 49
        16 1 28 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3730 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1152 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2113_2113 :
    rowColumnCheck integerGrams directData pair2113 2113 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair2113
    2113 pair_query2113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair2113
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair2113
      49 55 49 55 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2113.permutations pair_query2113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair2113
        2113 2113 170 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query2113
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 55 55
        0 0 49 55 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 49 55
        170 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3338 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 55 49
        170 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 49 49
        0 0 55 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3734 (by decide +kernel))
  · exact scalar063_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2113_2248 :
    rowColumnCheck integerGrams directData pair2113 2248 = true := by
  apply row_decoded_column integerGrams directData pair2113 pair2248
    2248 pair_query2248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair2248
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2113 pair2248
      49 55 59 65 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2113.permutations pair_query2248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2113 pair2248
        2113 2248 170 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2113 pair_query2248
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 65 55
        1 1 22 38 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0918 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 59 55
        171 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3348 ordered_query4008
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 59 65 49
        171 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3744 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 59 49
        1 1 28 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3750 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1152 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2114_0032 :
    rowColumnCheck integerGrams directData pair2114 32 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair0032
    32 pair_query0032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0032
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair0032
      49 56 0 32 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query2114.permutations pair_query0032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair0032
        2114 32 168 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0032
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 32 56
        153 2 17 7 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 0 56
        49 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 32 49
        49 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3752 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 0 49
        153 2 16 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3784 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0448 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_2114_0099 :
    rowColumnCheck integerGrams directData pair2114 99 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair0099
    99 pair_query0099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair0099
      49 56 1 33 0
      0 0 0 0
      pair_query2114.permutations pair_query0099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair0099
        2114 99 168 2 6 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0099
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 33 56
        145 2 18 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 1 56
        57 3 9 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query0123
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 1 33 49
        57 3 11 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3753 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 1 49
        145 2 16 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3785 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0457 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2114_0161 :
    rowColumnCheck integerGrams directData pair2114 161 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair0161
    161 pair_query0161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0161
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair0161
      49 56 2 30 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query2114.permutations pair_query0161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair0161
        2114 161 168 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0161
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 30 56
        17 1 12 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 2 56
        185 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3313 ordered_query0190
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 2 30 49
        185 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3754 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 2 49
        17 1 19 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3782 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0762 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_2114_0226 :
    rowColumnCheck integerGrams directData pair2114 226 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair0226
    226 pair_query0226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0226
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair0226
      49 56 3 31 0
      0 0 0 0
      pair_query2114.permutations pair_query0226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair0226
        2114 226 168 2 6 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0226
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 31 56
        25 2 18 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query2133
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 3 56
        177 3 9 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query0257
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 3 31 49
        177 3 11 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3755 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 31 3 49
        25 2 16 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3783 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0457 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2114_0415 :
    rowColumnCheck integerGrams directData pair2114 415 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair0415
    415 pair_query0415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0415
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair0415
      49 56 6 34 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2114.permutations pair_query0415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair0415
        2114 415 168 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0415
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 34 56
        21 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 34 6 56
        189 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3317 ordered_query0458
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 6 34 49
        189 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3758 ordered_query2327
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 6 49
        21 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3786 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2114_0650 :
    rowColumnCheck integerGrams directData pair2114 650 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair0650
    650 pair_query0650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0650
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair0650
      49 56 10 35 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2114.permutations pair_query0650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair0650
        2114 650 168 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0650
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 35 56
        85 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 35 10 56
        253 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3318 ordered_query0726
        mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 10 35 49
        253 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3762 ordered_query2394
        mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 10 49
        85 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3787 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2114_0869 :
    rowColumnCheck integerGrams directData pair2114 869 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair0869
    869 pair_query0869.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0869
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair0869
      49 56 14 36 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query2114.permutations pair_query0869.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair0869
        2114 869 168 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0869
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 36 56
        81 2 12 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 36 14 56
        249 4 3 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3319 ordered_query0994
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 14 36 49
        249 4 5 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3766 ordered_query2461
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 14 49
        81 2 16 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3788 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0451 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_2114_0961 :
    rowColumnCheck integerGrams directData pair2114 961 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair0961
    961 pair_query0961.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0961
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair0961
      49 56 16 25 0
      0 0 0 0
      pair_query2114.permutations pair_query0961.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair0961
        2114 961 168 2 6 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0961
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 25 56
        155 3 8 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query1731
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 16 56
        51 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 25 49
        51 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3768 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 25 16 49
        155 3 13 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3777 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2114_1012 :
    rowColumnCheck integerGrams directData pair2114 1012 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair1012
    1012 pair_query1012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair1012
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair1012
      49 56 17 26 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2114.permutations pair_query1012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair1012
        2114 1012 168 2 6 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query1012
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 26 56
        147 3 9 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query1798
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 17 56
        59 3 9 5 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query1195
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 17 26 49
        59 3 13 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3769 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 26 17 49
        147 3 13 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3778 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2114_1058 :
    rowColumnCheck integerGrams directData pair2114 1058 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair1058
    1058 pair_query1058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair1058
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair1058
      49 56 18 23 0
      0 0 0 0
      pair_query2114.permutations pair_query1058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair1058
        2114 1058 168 2 6 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query1058
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 23 56
        19 2 12 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 18 56
        187 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query1262
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 18 23 49
        187 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3770 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 18 49
        19 2 19 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2114_1107 :
    rowColumnCheck integerGrams directData pair2114 1107 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair1107
    1107 pair_query1107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair1107
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair1107
      49 56 19 24 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2114.permutations pair_query1107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair1107
        2114 1107 168 2 6 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query1107
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 24 56
        27 3 9 5 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3302 ordered_query1664
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 19 56
        179 3 9 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3307 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 24 49
        179 3 13 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3771 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 24 19 49
        27 3 13 4 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3776 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0238 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2114_1879 :
    rowColumnCheck integerGrams directData pair2114 1879 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair1879
    1879 pair_query1879.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair1879
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair1879
      49 56 39 46 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2114.permutations pair_query1879.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair1879
        2114 1879 168 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query1879
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 46 56
        16 1 22 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 39 56
        184 3 14 16 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3329 ordered_query2669
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 39 46 49
        184 3 15 17 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3791 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 39 49
        16 1 29 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3798 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1192 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2114_2114 :
    rowColumnCheck integerGrams directData pair2114 2114 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair2114
    2114 pair_query2114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair2114
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair2114
      49 56 49 56 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query2114.permutations pair_query2114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair2114
        2114 2114 168 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query2114
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 56 56
        0 0 49 56 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 49 56
        168 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3339 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 56 49
        168 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 49 49
        0 0 56 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3801 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_2114_2249 :
    rowColumnCheck integerGrams directData pair2114 2249 = true := by
  apply row_decoded_column integerGrams directData pair2114 pair2249
    2249 pair_query2249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair2249
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2114 pair2249
      49 56 59 66 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query2114.permutations pair_query2249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2114 pair2249
        2114 2249 168 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query2114 pair_query2249
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 66 56
        1 1 22 39 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 59 56
        169 3 14 16 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3349 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 66 49
        169 3 15 17 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3811 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 59 49
        1 1 29 32 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3818 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1192 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_2115_0039 :
    rowColumnCheck integerGrams directData pair2115 39 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0039
    39 pair_query0039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0039
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0039
      49 57 0 39 0
      0 0 0 0
      pair_query2115.permutations pair_query0039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0039
        2115 39 137 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0039
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 39 57
        153 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 0 57
        16 1 22 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 39 49
        16 1 10 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 0 49
        153 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_0106 :
    rowColumnCheck integerGrams directData pair2115 106 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0106
    106 pair_query0106.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0106
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0106
      49 57 1 40 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2115.permutations pair_query0106.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0106
        2115 106 137 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0106
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 40 57
        145 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 1 57
        24 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 40 49
        24 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 1 49
        145 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2115_0168 :
    rowColumnCheck integerGrams directData pair2115 168 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0168
    168 pair_query0168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0168
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0168
      49 57 2 37 0
      0 0 0 0
      pair_query2115.permutations pair_query0168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0168
        2115 168 137 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0168
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 37 57
        17 1 12 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 2 57
        152 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 37 49
        152 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 2 49
        17 1 30 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1202 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_0233 :
    rowColumnCheck integerGrams directData pair2115 233 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0233
    233 pair_query0233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0233
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0233
      49 57 3 38 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2115.permutations pair_query0233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0233
        2115 233 137 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0233
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 38 57
        25 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3286 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 3 57
        144 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 38 49
        144 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3822 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 3 49
        25 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3857 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2115_0422 :
    rowColumnCheck integerGrams directData pair2115 422 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0422
    422 pair_query0422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0422
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0422
      49 57 6 41 0
      0 0 0 0
      pair_query2115.permutations pair_query0422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0422
        2115 422 137 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0422
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 41 57
        21 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 6 57
        156 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 41 49
        156 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3825 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 6 49
        21 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_0657 :
    rowColumnCheck integerGrams directData pair2115 657 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0657
    657 pair_query0657.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0657
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0657
      49 57 10 42 0
      0 0 0 0
      pair_query2115.permutations pair_query0657.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0657
        2115 657 137 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0657
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 42 57
        85 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 10 57
        220 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 42 49
        220 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 10 49
        85 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_0876 :
    rowColumnCheck integerGrams directData pair2115 876 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair0876
    876 pair_query0876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair0876
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair0876
      49 57 14 43 0
      0 0 0 0
      pair_query2115.permutations pair_query0876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair0876
        2115 876 137 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query0876
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 43 57
        81 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 14 57
        216 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 43 49
        216 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 14 49
        81 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_1079 :
    rowColumnCheck integerGrams directData pair2115 1079 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair1079
    1079 pair_query1079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair1079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair1079
      49 57 18 44 0
      0 0 0 0
      pair_query2115.permutations pair_query1079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair1079
        2115 1079 137 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query1079
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 44 57
        19 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 18 57
        154 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 44 49
        154 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3837 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 18 49
        19 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_1395 :
    rowColumnCheck integerGrams directData pair2115 1395 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair1395
    1395 pair_query1395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair1395
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair1395
      49 57 25 45 0
      0 0 0 0
      pair_query2115.permutations pair_query1395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair1395
        2115 1395 137 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query1395
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 45 57
        51 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 25 57
        186 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 45 49
        186 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 25 49
        51 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2115_1662 :
    rowColumnCheck integerGrams directData pair2115 1662 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair1662
    1662 pair_query1662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair1662
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair1662
      49 57 32 46 0
      0 0 0 0
      pair_query2115.permutations pair_query1662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair1662
        2115 1662 137 2 11 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query1662
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 46 57
        49 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 32 57
        184 3 14 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 46 49
        184 3 7 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3851 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 32 49
        49 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_2080 :
    rowColumnCheck integerGrams directData pair2115 2080 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair2080
    2080 pair_query2080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair2080
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair2080
      49 57 47 59 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2115.permutations pair_query2080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair2080
        2115 2080 137 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query2080
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 59 57
        136 1 18 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 47 57
        1 1 22 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 59 49
        1 1 30 32 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 47 49
        136 1 9 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0368 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2115_2100 :
    rowColumnCheck integerGrams directData pair2115 2100 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair2100
    2100 pair_query2100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair2100
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair2100
      49 57 48 60 0
      0 0 0 0
      pair_query2115.permutations pair_query2100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair2100
        2115 2100 137 2 11 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query2100
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 60 57
        128 1 28 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 48 57
        9 2 22 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 60 49
        9 2 24 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 48 49
        128 1 9 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0398 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2115_2115 :
    rowColumnCheck integerGrams directData pair2115 2115 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair2115
    2115 pair_query2115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair2115
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair2115
      49 57 49 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2115.permutations pair_query2115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair2115
        2115 2115 137 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query2115
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 57 57
        0 0 49 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 49 57
        137 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 57 49
        137 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 49 49
        0 0 57 49 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3868 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2115_2133 :
    rowColumnCheck integerGrams directData pair2115 2133 = true := by
  apply row_decoded_column integerGrams directData pair2115 pair2133
    2133 pair_query2133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2115 pair2133
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2115 pair2133
      49 57 50 58 0
      0 0 0 0
      pair_query2115.permutations pair_query2133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2115 pair2133
        2115 2133 137 2 11 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2115 pair_query2133
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 58 57
        8 1 28 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 50 57
        129 2 22 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 58 49
        129 2 24 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 50 49
        8 1 9 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0398 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2116_0040 :
    rowColumnCheck integerGrams directData pair2116 40 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0040
    40 pair_query0040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0040
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0040
      49 58 0 40 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query2116.permutations pair_query0040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0040
        2116 40 129 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0040
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 40 58
        153 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 0 58
        24 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 40 49
        24 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3886 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 0 49
        153 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3926 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_2116_0105 :
    rowColumnCheck integerGrams directData pair2116 105 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0105
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0105
      49 58 1 39 0
      0 0 0 0
      pair_query2116.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0105
        2116 105 129 2 12 9 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 39 58
        145 2 18 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 1 58
        16 1 22 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0881 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 39 49
        16 1 11 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 1 49
        145 2 27 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3925 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2116_0169 :
    rowColumnCheck integerGrams directData pair2116 169 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0169
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0169
      49 58 2 38 0
      0 0 0 0
      pair_query2116.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0169
        2116 169 129 2 12 8 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 38 58
        17 1 12 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 2 58
        144 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 38 49
        144 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3888 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 2 49
        17 1 31 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1242 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2116_0232 :
    rowColumnCheck integerGrams directData pair2116 232 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0232
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0232
      49 58 3 37 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query2116.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0232
        2116 232 129 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 37 58
        25 2 18 20 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 3 58
        152 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 37 49
        152 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 3 49
        25 2 25 9 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_2116_0482 :
    rowColumnCheck integerGrams directData pair2116 482 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0482
    482 pair_query0482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0482
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0482
      49 58 7 41 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query0482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0482
        2116 482 129 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0482
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 41 58
        29 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query2805
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 7 58
        156 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0527
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 7 41 49
        156 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3893 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 41 7 49
        29 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3927 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_0713 :
    rowColumnCheck integerGrams directData pair2116 713 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0713
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0713
      49 58 11 42 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0713
        2116 713 129 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 42 58
        93 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3294 ordered_query2872
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 11 58
        220 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0795
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 11 42 49
        220 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3897 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 42 11 49
        93 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3928 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_0928 :
    rowColumnCheck integerGrams directData pair2116 928 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair0928
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair0928
      49 58 15 43 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair0928
        2116 928 129 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 43 58
        89 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3298 ordered_query2939
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 15 58
        216 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query1063
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 15 43 49
        216 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3901 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 43 15 49
        89 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3929 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2116_1127 :
    rowColumnCheck integerGrams directData pair2116 1127 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair1127
    1127 pair_query1127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair1127
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair1127
      49 58 19 44 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query1127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair1127
        2116 1127 129 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query1127
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 44 58
        27 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 19 58
        154 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query1331
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 19 44 49
        154 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3905 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 19 49
        27 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3930 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_1436 :
    rowColumnCheck integerGrams directData pair2116 1436 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair1436
    1436 pair_query1436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair1436
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair1436
      49 58 26 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query1436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair1436
        2116 1436 129 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query1436
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 45 58
        59 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 26 58
        186 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 45 49
        186 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3912 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 26 49
        59 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_1696 :
    rowColumnCheck integerGrams directData pair2116 1696 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair1696
    1696 pair_query1696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair1696
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair1696
      49 58 33 46 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2116.permutations pair_query1696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair1696
        2116 1696 129 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query1696
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 46 58
        57 3 9 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query3140
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 33 58
        184 3 14 4 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query2269
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 33 46 49
        184 3 9 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3919 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 46 33 49
        57 3 16 4 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3932 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2116_2081 :
    rowColumnCheck integerGrams directData pair2116 2081 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair2081
    2081 pair_query2081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair2081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair2081
      49 58 47 60 0
      0 0 0 0
      pair_query2116.permutations pair_query2081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair2081
        2116 2081 129 2 12 10 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query2081
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 60 58
        136 1 18 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 47 58
        9 2 22 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 60 49
        9 2 25 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 47 49
        136 1 29 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1168 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2116_2099 :
    rowColumnCheck integerGrams directData pair2116 2099 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair2099
    2099 pair_query2099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair2099
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair2099
      49 58 48 59 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2116.permutations pair_query2099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair2099
        2116 2099 129 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query2099
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 59 58
        128 1 28 29 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3331 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 48 58
        1 1 22 21 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0901 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 59 49
        1 1 31 32 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3934 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 48 49
        128 1 39 38 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3945 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1598 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2116_2116 :
    rowColumnCheck integerGrams directData pair2116 2116 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair2116
    2116 pair_query2116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair2116
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair2116
      49 58 49 58 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2116.permutations pair_query2116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair2116
        2116 2116 129 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query2116
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 58 58
        0 0 49 58 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 49 58
        129 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 58 49
        129 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 49 49
        0 0 58 49 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3935 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2116_2132 :
    rowColumnCheck integerGrams directData pair2116 2132 = true := by
  apply row_decoded_column integerGrams directData pair2116 pair2132
    2132 pair_query2132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2116 pair2132
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2116 pair2132
      49 58 50 57 0
      0 0 0 0
      pair_query2116.permutations pair_query2132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2116 pair2132
        2116 2132 129 2 12 11 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2116 pair_query2132
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 57 58
        8 1 28 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 50 58
        137 2 21 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 57 49
        137 2 26 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3936 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 50 49
        8 1 19 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0798 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0037 :
    rowColumnCheck integerGrams directData pair2117 37 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0037
      49 59 0 37 0
      0 0 0 0
      pair_query2117.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0037
        2117 37 1 1 12 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 37 59
        153 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 0 59
        152 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 37 49
        152 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3953 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 0 49
        153 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0104 :
    rowColumnCheck integerGrams directData pair2117 104 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0104
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0104
      49 59 1 38 0
      0 0 0 0
      pair_query2117.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0104
        2117 104 1 1 12 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 38 59
        145 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 1 59
        144 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 38 49
        144 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 1 49
        145 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0170 :
    rowColumnCheck integerGrams directData pair2117 170 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0170
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0170
      49 59 2 39 0
      0 0 0 0
      pair_query2117.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0170
        2117 170 1 1 12 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 39 59
        17 1 12 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 2 59
        16 1 22 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 39 49
        16 1 12 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 2 49
        17 1 32 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1282 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0235 :
    rowColumnCheck integerGrams directData pair2117 235 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0235
      49 59 3 40 0
      0 0 0 0
      pair_query2117.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0235
        2117 235 1 1 12 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 40 59
        25 2 18 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 3 59
        24 2 22 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 40 49
        24 2 18 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 3 49
        25 2 26 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3993 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0299 :
    rowColumnCheck integerGrams directData pair2117 299 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0299
      49 59 4 41 0
      0 0 0 0
      pair_query2117.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0299
        2117 299 1 1 12 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 41 59
        157 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query2806
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 4 59
        156 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0327
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 4 41 49
        156 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3957 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 41 4 49
        157 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3994 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2117_0542 :
    rowColumnCheck integerGrams directData pair2117 542 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0542
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0542
      49 59 8 42 0
      0 0 0 0
      pair_query2117.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0542
        2117 542 1 1 12 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 42 59
        221 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query2873
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 8 59
        220 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0595
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 8 42 49
        220 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3961 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 42 8 49
        221 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3995 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0769 :
    rowColumnCheck integerGrams directData pair2117 769 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0769
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0769
      49 59 12 43 0
      0 0 0 0
      pair_query2117.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0769
        2117 769 1 1 12 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 43 59
        217 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query2940
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 12 59
        216 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0863
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 12 43 49
        216 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3965 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 43 12 49
        217 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3996 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_0980 :
    rowColumnCheck integerGrams directData pair2117 980 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair0980
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair0980
      49 59 16 44 0
      0 0 0 0
      pair_query2117.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair0980
        2117 980 1 1 12 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 44 59
        155 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 16 59
        154 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 44 49
        154 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 16 49
        155 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3997 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_1310 :
    rowColumnCheck integerGrams directData pair2117 1310 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair1310
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair1310
      49 59 23 45 0
      0 0 0 0
      pair_query2117.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair1310
        2117 1310 1 1 12 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 45 59
        187 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 23 59
        186 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 45 49
        186 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3976 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 23 49
        187 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_1591 :
    rowColumnCheck integerGrams directData pair2117 1591 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair1591
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair1591
      49 59 30 46 0
      0 0 0 0
      pair_query2117.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair1591
        2117 1591 1 1 12 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 46 59
        185 3 8 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query3141
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 30 59
        184 3 14 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query2069
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 30 46 49
        184 3 8 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3983 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 46 30 49
        185 3 16 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3999 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0289 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2117_2078 :
    rowColumnCheck integerGrams directData pair2117 2078 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2078
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2078
      49 59 47 57 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2117.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2078
        2117 2078 1 1 12 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 57 59
        136 1 18 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 47 59
        137 2 21 20 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3340 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 57 49
        137 2 25 24 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4000 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 47 49
        136 1 19 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4010 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0768 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2117_2098 :
    rowColumnCheck integerGrams directData pair2117 2098 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2098
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2098
      49 59 48 58 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2117.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2098
        2117 2098 1 1 12 11 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 58 59
        128 1 28 39 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 48 59
        129 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3341 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 58 49
        129 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4001 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 48 49
        128 1 29 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1198 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2117_2117 :
    rowColumnCheck integerGrams directData pair2117 2117 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2117
    2117 pair_query2117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2117
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2117
      49 59 49 59 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2117.permutations pair_query2117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2117
        2117 2117 1 1 12 12 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2117
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 59 59
        0 0 49 59 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 49 59
        1 1 22 22 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 59 49
        1 1 32 32 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 49 49
        0 0 59 49 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4002 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2117_2135 :
    rowColumnCheck integerGrams directData pair2117 2135 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2135
    2135 pair_query2135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2135
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2135
      49 59 50 60 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2117.permutations pair_query2135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2135
        2117 2135 1 1 12 13 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2135
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 60 59
        8 1 28 39 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 50 59
        9 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3343 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 60 49
        9 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4003 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 50 49
        8 1 29 38 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1198 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2117_2152 :
    rowColumnCheck integerGrams directData pair2117 2152 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2152
    2152 pair_query2152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2152
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2152
      49 59 51 61 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2117.permutations pair_query2152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2152
        2117 2152 1 1 12 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2152
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 61 59
        140 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3334 ordered_query4146
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 51 59
        141 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3344 ordered_query3476
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 51 61 49
        141 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4004 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 61 51 49
        140 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4014 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2117_2168 :
    rowColumnCheck integerGrams directData pair2117 2168 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2168
    2168 pair_query2168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2168
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2168
      49 59 52 62 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2117.permutations pair_query2168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2168
        2117 2168 1 1 12 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2168
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 52 62 59
        204 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3335 ordered_query4213
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 62 52 59
        205 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3345 ordered_query3543
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 52 62 49
        205 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4005 ordered_query4203
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 62 52 49
        204 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4015 ordered_query3533
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2117_2183 :
    rowColumnCheck integerGrams directData pair2117 2183 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2183
    2183 pair_query2183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2183
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2183
      49 59 53 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2117.permutations pair_query2183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2183
        2117 2183 1 1 12 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2183
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 53 63 59
        200 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3336 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 53 59
        201 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3346 ordered_query3610
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 53 63 49
        201 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4006 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 53 49
        200 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4016 ordered_query3600
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2117_2197 :
    rowColumnCheck integerGrams directData pair2117 2197 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2197
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2197
      49 59 54 64 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2117.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2197
        2117 2197 1 1 12 17 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 64 59
        138 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3337 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 54 59
        139 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3347 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 64 49
        139 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4007 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 54 49
        138 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4017 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2117_2210 :
    rowColumnCheck integerGrams directData pair2117 2210 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2210
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2210
      49 59 55 65 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2117.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2210
        2117 2210 1 1 12 18 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 65 59
        170 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3338 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 55 59
        171 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3348 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 65 49
        171 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4008 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 55 49
        170 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4018 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2117_2222 :
    rowColumnCheck integerGrams directData pair2117 2222 = true := by
  apply row_decoded_column integerGrams directData pair2117 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2117 pair2222
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2117 pair2222
      49 59 56 66 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2117.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2117 pair2222
        2117 2222 1 1 12 19 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2117 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 66 59
        168 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3339 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 56 59
        169 3 14 15 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3349 ordered_query3811
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 56 66 49
        169 3 16 17 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4009 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 56 49
        168 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4019 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2118_0038 :
    rowColumnCheck integerGrams directData pair2118 38 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair0038
    38 pair_query0038.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair0038
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair0038
      49 60 0 38 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query2118.permutations pair_query0038.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair0038
        2118 38 9 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query0038
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 38 60
        153 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 0 60
        144 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 38 49
        144 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4020 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 0 49
        153 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4058 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_2118_0103 :
    rowColumnCheck integerGrams directData pair2118 103 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair0103
    103 pair_query0103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair0103
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair0103
      49 60 1 37 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query2118.permutations pair_query0103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair0103
        2118 103 9 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query0103
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 37 60
        145 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3284 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 1 60
        152 2 21 8 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 37 49
        152 2 19 24 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4021 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 1 49
        145 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4057 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_2118_0171 :
    rowColumnCheck integerGrams directData pair2118 171 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair0171
    171 pair_query0171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair0171
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair0171
      49 60 2 40 0
      0 0 0 0
      pair_query2118.permutations pair_query0171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair0171
        2118 171 9 2 12 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query0171
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 40 60
        17 1 12 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 2 60
        24 2 22 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 40 49
        24 2 19 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 2 49
        17 1 33 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1322 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2118_0234 :
    rowColumnCheck integerGrams directData pair2118 234 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair0234
    234 pair_query0234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair0234
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair0234
      49 60 3 39 0
      0 0 0 0
      pair_query2118.permutations pair_query0234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair0234
        2118 234 9 2 12 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query0234
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 39 60
        25 2 18 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 3 60
        16 1 22 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0883 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 39 49
        16 1 13 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 3 49
        25 2 27 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2118_0361 :
    rowColumnCheck integerGrams directData pair2118 361 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair0361
    361 pair_query0361.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair0361
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair0361
      49 60 5 41 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query0361.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair0361
        2118 361 9 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query0361
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 41 60
        149 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3288 ordered_query2807
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 5 60
        156 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 41 49
        156 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4025 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 41 5 49
        149 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4061 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2118_0600 :
    rowColumnCheck integerGrams directData pair2118 600 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair0600
    600 pair_query0600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair0600
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair0600
      49 60 9 42 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query0600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair0600
        2118 600 9 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query0600
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 42 60
        213 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3292 ordered_query2874
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 9 60
        220 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 42 49
        220 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4029 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 42 9 49
        213 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4062 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2118_0823 :
    rowColumnCheck integerGrams directData pair2118 823 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair0823
    823 pair_query0823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair0823
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair0823
      49 60 13 43 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query0823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair0823
        2118 823 9 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query0823
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 43 60
        209 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3296 ordered_query2941
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 13 60
        216 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0931
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 13 43 49
        216 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4033 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 43 13 49
        209 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4063 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2118_1030 :
    rowColumnCheck integerGrams directData pair2118 1030 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair1030
    1030 pair_query1030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair1030
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair1030
      49 60 17 44 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query1030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair1030
        2118 1030 9 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query1030
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 44 60
        147 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3300 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 17 60
        154 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3327 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 44 49
        154 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4037 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 17 49
        147 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4064 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2118_1353 :
    rowColumnCheck integerGrams directData pair2118 1353 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair1353
    1353 pair_query1353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair1353
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair1353
      49 60 24 45 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query1353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair1353
        2118 1353 9 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query1353
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 45 60
        179 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3307 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 24 60
        186 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3328 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 45 49
        186 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4044 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 24 49
        179 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4065 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2118_1627 :
    rowColumnCheck integerGrams directData pair2118 1627 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair1627
    1627 pair_query1627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair1627
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair1627
      49 60 31 46 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2118.permutations pair_query1627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair1627
        2118 1627 9 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query1627
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 46 60
        177 3 9 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3314 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 31 60
        184 3 14 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3329 ordered_query2137
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 31 46 49
        184 3 10 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4051 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 31 49
        177 3 16 4 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4066 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2118_2079 :
    rowColumnCheck integerGrams directData pair2118 2079 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair2079
    2079 pair_query2079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair2079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair2079
      49 60 47 58 0
      0 0 0 0
      pair_query2118.permutations pair_query2079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair2079
        2118 2079 9 2 12 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query2079
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 58 60
        136 1 18 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 47 60
        129 2 22 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 58 49
        129 2 25 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 47 49
        136 1 39 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1568 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2118_2097 :
    rowColumnCheck integerGrams directData pair2118 2097 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair2097
    2097 pair_query2097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair2097
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair2097
      49 60 48 57 0
      0 0 0 0
      pair_query2118.permutations pair_query2097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair2097
        2118 2097 9 2 12 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query2097
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 57 60
        128 1 28 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 48 60
        137 2 21 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 57 49
        137 2 27 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 48 49
        128 1 19 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0798 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2118_2118 :
    rowColumnCheck integerGrams directData pair2118 2118 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair2118
    2118 pair_query2118.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair2118
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair2118
      49 60 49 60 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2118.permutations pair_query2118.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair2118
        2118 2118 9 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query2118
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 60 60
        0 0 49 60 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 49 60
        9 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 60 49
        9 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4069 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 49 49
        0 0 60 49 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4069 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2118_2134 :
    rowColumnCheck integerGrams directData pair2118 2134 = true := by
  apply row_decoded_column integerGrams directData pair2118 pair2134
    2134 pair_query2134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2118 pair2134
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2118 pair2134
      49 60 50 59 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2118.permutations pair_query2134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2118 pair2134
        2118 2134 9 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2118 pair_query2134
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 59 60
        8 1 28 29 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3333 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 50 60
        1 1 22 23 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 59 49
        1 1 33 32 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4070 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 50 49
        8 1 39 38 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4079 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1598 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2119_0172 :
    rowColumnCheck integerGrams directData pair2119 172 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0172
    172 pair_query0172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0172
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0172
      49 61 2 41 0
      0 0 0 0
      pair_query2119.permutations pair_query0172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0172
        2119 172 141 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0172
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 41 61
        17 1 12 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 2 61
        156 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 41 49
        156 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4089 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 2 49
        17 1 34 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1362 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2119_0297 :
    rowColumnCheck integerGrams directData pair2119 297 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0297
    297 pair_query0297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0297
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0297
      49 61 4 39 0
      0 0 0 0
      pair_query2119.permutations pair_query0297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0297
        2119 297 141 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0297
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 39 61
        157 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 4 61
        16 1 22 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 39 49
        16 1 14 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 4 49
        157 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2119_0360 :
    rowColumnCheck integerGrams directData pair2119 360 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0360
    360 pair_query0360.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0360
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0360
      49 61 5 40 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2119.permutations pair_query0360.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0360
        2119 360 141 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0360
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 40 61
        149 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 5 61
        24 2 22 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 40 49
        24 2 11 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4092 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 5 49
        149 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4127 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2119_0418 :
    rowColumnCheck integerGrams directData pair2119 418 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0418
    418 pair_query0418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0418
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0418
      49 61 6 37 0
      0 0 0 0
      pair_query2119.permutations pair_query0418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0418
        2119 418 141 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0418
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 37 61
        21 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 6 61
        152 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 37 49
        152 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 6 49
        21 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2119_0479 :
    rowColumnCheck integerGrams directData pair2119 479 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0479
    479 pair_query0479.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0479
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0479
      49 61 7 38 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2119.permutations pair_query0479.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0479
        2119 479 141 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0479
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 38 61
        29 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3290 ordered_query2607
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 7 61
        144 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 38 49
        144 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4094 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 38 7 49
        29 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4125 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2119_0658 :
    rowColumnCheck integerGrams directData pair2119 658 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0658
    658 pair_query0658.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0658
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0658
      49 61 10 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2119.permutations pair_query0658.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0658
        2119 658 141 3 7 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0658
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 43 61
        85 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 10 61
        216 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 43 49
        216 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4097 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 10 49
        85 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2119_0875 :
    rowColumnCheck integerGrams directData pair2119 875 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair0875
    875 pair_query0875.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair0875
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair0875
      49 61 14 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2119.permutations pair_query0875.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair0875
        2119 875 141 3 7 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query0875
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 42 61
        81 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3297 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 14 61
        220 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 42 49
        220 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4101 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 14 49
        81 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2119_2119 :
    rowColumnCheck integerGrams directData pair2119 2119 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair2119
    2119 pair_query2119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair2119
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair2119
      49 61 49 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2119.permutations pair_query2119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair2119
        2119 2119 141 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query2119
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 61 61
        0 0 49 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 49 61
        141 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3344 ordered_query3344
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 49 61 49
        141 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4136 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 49 49
        0 0 61 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4136 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2119_2150 :
    rowColumnCheck integerGrams directData pair2119 2150 = true := by
  apply row_decoded_column integerGrams directData pair2119 pair2150
    2150 pair_query2150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2119 pair2150
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2119 pair2150
      49 61 51 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2119.permutations pair_query2150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2119 pair2150
        2119 2150 141 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2119 pair_query2150
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 59 61
        140 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3334 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 51 61
        1 1 22 24 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0904 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 59 49
        1 1 34 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 51 49
        140 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2120_0173 :
    rowColumnCheck integerGrams directData pair2120 173 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0173
    173 pair_query0173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0173
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0173
      49 62 2 42 0
      0 0 0 0
      pair_query2120.permutations pair_query0173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0173
        2120 173 205 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0173
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 42 62
        17 1 12 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 2 62
        220 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 42 49
        220 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 2 49
        17 1 35 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1402 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2120_0424 :
    rowColumnCheck integerGrams directData pair2120 424 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0424
    424 pair_query0424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0424
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0424
      49 62 6 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2120.permutations pair_query0424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0424
        2120 424 205 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0424
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 43 62
        21 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3289 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 6 62
        216 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 43 49
        216 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4160 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 6 49
        21 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2120_0539 :
    rowColumnCheck integerGrams directData pair2120 539 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0539
    539 pair_query0539.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0539
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0539
      49 62 8 39 0
      0 0 0 0
      pair_query2120.permutations pair_query0539.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0539
        2120 539 205 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0539
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 39 62
        221 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 8 62
        16 1 22 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0885 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 39 49
        16 1 15 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 8 49
        221 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2120_0598 :
    rowColumnCheck integerGrams directData pair2120 598 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0598
    598 pair_query0598.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0598
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0598
      49 62 9 40 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2120.permutations pair_query0598.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0598
        2120 598 205 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0598
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 40 62
        213 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3292 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 9 62
        24 2 22 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 40 49
        24 2 12 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4163 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 9 49
        213 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4194 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2120_0652 :
    rowColumnCheck integerGrams directData pair2120 652 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0652
    652 pair_query0652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0652
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0652
      49 62 10 37 0
      0 0 0 0
      pair_query2120.permutations pair_query0652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0652
        2120 652 205 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0652
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 37 62
        85 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 10 62
        152 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 37 49
        152 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4164 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 10 49
        85 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2120_0709 :
    rowColumnCheck integerGrams directData pair2120 709 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0709
    709 pair_query0709.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0709
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0709
      49 62 11 38 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2120.permutations pair_query0709.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0709
        2120 709 205 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0709
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 38 62
        93 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3294 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 11 62
        144 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 38 49
        144 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4165 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 11 49
        93 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4192 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2120_0874 :
    rowColumnCheck integerGrams directData pair2120 874 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair0874
    874 pair_query0874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair0874
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair0874
      49 62 14 41 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2120.permutations pair_query0874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair0874
        2120 874 205 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query0874
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 41 62
        81 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 14 62
        156 3 14 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query1000
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 14 41 49
        156 3 12 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4168 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 14 49
        81 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2120_2120 :
    rowColumnCheck integerGrams directData pair2120 2120 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair2120
    2120 pair_query2120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair2120
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair2120
      49 62 49 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2120.permutations pair_query2120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair2120
        2120 2120 205 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query2120
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 62 62
        0 0 49 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 62 49 62
        205 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3345 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 62 49
        205 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query4203
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 49 49
        0 0 62 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4203 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2120_2165 :
    rowColumnCheck integerGrams directData pair2120 2165 = true := by
  apply row_decoded_column integerGrams directData pair2120 pair2165
    2165 pair_query2165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2120 pair2165
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2120 pair2165
      49 62 52 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2120.permutations pair_query2165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2120 pair2165
        2120 2165 205 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2120 pair_query2165
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 52 59 62
        204 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3335 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 52 62
        1 1 22 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 59 49
        1 1 35 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 52 49
        204 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4213 ordered_query3533
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2121_0174 :
    rowColumnCheck integerGrams directData pair2121 174 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair0174
    174 pair_query0174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair0174
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair0174
      49 63 2 43 0
      0 0 0 0
      pair_query2121.permutations pair_query0174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair0174
        2121 174 201 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query0174
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 43 63
        17 1 12 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 2 63
        216 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3326 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 43 49
        216 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4223 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 2 49
        17 1 36 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1442 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2121_0423 :
    rowColumnCheck integerGrams directData pair2121 423 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair0423
    423 pair_query0423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair0423
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair0423
      49 63 6 42 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2121.permutations pair_query0423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair0423
        2121 423 201 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query0423
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 42 63
        21 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 6 63
        220 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 42 49
        220 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 6 49
        21 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2121_0656 :
    rowColumnCheck integerGrams directData pair2121 656 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair0656
    656 pair_query0656.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair0656
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair0656
      49 63 10 41 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2121.permutations pair_query0656.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair0656
        2121 656 201 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query0656
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 41 63
        85 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3293 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 10 63
        156 3 14 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3324 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 41 49
        156 3 13 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4231 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 10 49
        85 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4262 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2121_0765 :
    rowColumnCheck integerGrams directData pair2121 765 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair0765
    765 pair_query0765.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair0765
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair0765
      49 63 12 39 0
      0 0 0 0
      pair_query2121.permutations pair_query0765.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair0765
        2121 765 201 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query0765
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 39 63
        217 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query2676
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 12 63
        16 1 22 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0886 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 39 49
        16 1 16 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 39 12 49
        217 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4260 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2121_0820 :
    rowColumnCheck integerGrams directData pair2121 820 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair0820
    820 pair_query0820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair0820
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair0820
      49 63 13 40 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2121.permutations pair_query0820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair0820
        2121 820 201 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query0820
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 40 63
        209 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query2743
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 13 63
        24 2 22 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 40 49
        24 2 13 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 40 13 49
        209 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4261 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2121_0870 :
    rowColumnCheck integerGrams directData pair2121 870 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair0870
    870 pair_query0870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair0870
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair0870
      49 63 14 37 0
      0 0 0 0
      pair_query2121.permutations pair_query0870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair0870
        2121 870 201 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query0870
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 37 63
        81 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 14 63
        152 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 37 49
        152 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 14 49
        81 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2121_0923 :
    rowColumnCheck integerGrams directData pair2121 923 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair0923
    923 pair_query0923.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair0923
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair0923
      49 63 15 38 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2121.permutations pair_query0923.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair0923
        2121 923 201 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query0923
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 38 63
        89 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3298 ordered_query2609
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 15 63
        144 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 38 49
        144 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4236 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 38 15 49
        89 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4259 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2121_2121 :
    rowColumnCheck integerGrams directData pair2121 2121 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair2121
    2121 pair_query2121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair2121
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair2121
      49 63 49 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2121.permutations pair_query2121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair2121
        2121 2121 201 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query2121
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 63 63
        0 0 49 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 49 63
        201 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3346 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 63 49
        201 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4270 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 49 49
        0 0 63 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4270 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2121_2179 :
    rowColumnCheck integerGrams directData pair2121 2179 = true := by
  apply row_decoded_column integerGrams directData pair2121 pair2179
    2179 pair_query2179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2121 pair2179
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2121 pair2179
      49 63 53 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2121.permutations pair_query2179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2121 pair2179
        2121 2179 201 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2121 pair_query2179
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 53 59 63
        200 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3336 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 53 63
        1 1 22 26 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0906 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 59 49
        1 1 36 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 53 49
        200 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4280 ordered_query3600
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2122_0175 :
    rowColumnCheck integerGrams directData pair2122 175 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair0175
    175 pair_query0175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair0175
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair0175
      49 64 2 44 0
      0 0 0 0
      pair_query2122.permutations pair_query0175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair0175
        2122 175 139 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query0175
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 44 64
        17 1 12 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 2 64
        154 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query0198
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 2 44 49
        154 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4290 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 2 49
        17 1 37 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1482 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2122_0975 :
    rowColumnCheck integerGrams directData pair2122 975 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair0975
    975 pair_query0975.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair0975
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair0975
      49 64 16 39 0
      0 0 0 0
      pair_query2122.permutations pair_query0975.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair0975
        2122 975 139 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query0975
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 39 64
        155 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 16 64
        16 1 22 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0887 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 39 49
        16 1 17 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 16 49
        155 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4327 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2122_1026 :
    rowColumnCheck integerGrams directData pair2122 1026 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair1026
    1026 pair_query1026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair1026
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair1026
      49 64 17 40 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2122.permutations pair_query1026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair1026
        2122 1026 139 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query1026
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 40 64
        147 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 17 64
        24 2 22 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 40 49
        24 2 14 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4305 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 17 49
        147 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2122_1072 :
    rowColumnCheck integerGrams directData pair2122 1072 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair1072
    1072 pair_query1072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair1072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair1072
      49 64 18 37 0
      0 0 0 0
      pair_query2122.permutations pair_query1072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair1072
        2122 1072 139 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query1072
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 37 64
        19 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 18 64
        152 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 37 49
        152 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4306 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 18 49
        19 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2122_1121 :
    rowColumnCheck integerGrams directData pair2122 1121 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair1121
    1121 pair_query1121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair1121
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair1121
      49 64 19 38 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2122.permutations pair_query1121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair1121
        2122 1121 139 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query1121
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 38 64
        27 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3302 ordered_query2610
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 19 64
        144 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 38 49
        144 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4307 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 38 19 49
        27 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4326 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2122_1396 :
    rowColumnCheck integerGrams directData pair2122 1396 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair1396
    1396 pair_query1396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair1396
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair1396
      49 64 25 46 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2122.permutations pair_query1396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair1396
        2122 1396 139 3 7 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query1396
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 46 64
        51 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 25 64
        184 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query1739
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 25 46 49
        184 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4313 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 25 49
        51 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4334 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2122_1661 :
    rowColumnCheck integerGrams directData pair2122 1661 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair1661
    1661 pair_query1661.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair1661
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair1661
      49 64 32 45 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2122.permutations pair_query1661.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair1661
        2122 1661 139 3 7 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query1661
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 45 64
        49 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 32 64
        186 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3328 ordered_query2208
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 32 45 49
        186 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4320 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 32 49
        49 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4333 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2122_2122 :
    rowColumnCheck integerGrams directData pair2122 2122 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair2122
    2122 pair_query2122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair2122
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair2122
      49 64 49 64 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2122.permutations pair_query2122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair2122
        2122 2122 139 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query2122
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 64 64
        0 0 49 64 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 49 64
        139 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3347 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 64 49
        139 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4337 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 49 49
        0 0 64 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4337 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2122_2192 :
    rowColumnCheck integerGrams directData pair2122 2192 = true := by
  apply row_decoded_column integerGrams directData pair2122 pair2192
    2192 pair_query2192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2122 pair2192
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2122 pair2192
      49 64 54 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2122.permutations pair_query2192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2122 pair2192
        2122 2192 139 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2122 pair_query2192
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 59 64
        138 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3337 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 54 64
        1 1 22 27 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0907 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 59 49
        1 1 37 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 54 49
        138 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4347 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2123_0176 :
    rowColumnCheck integerGrams directData pair2123 176 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair0176
    176 pair_query0176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair0176
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair0176
      49 65 2 45 0
      0 0 0 0
      pair_query2123.permutations pair_query0176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair0176
        2123 176 171 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query0176
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 45 65
        17 1 12 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 2 65
        186 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 45 49
        186 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4357 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 2 49
        17 1 38 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1522 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2123_1081 :
    rowColumnCheck integerGrams directData pair2123 1081 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair1081
    1081 pair_query1081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair1081
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair1081
      49 65 18 46 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2123.permutations pair_query1081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair1081
        2123 1081 171 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query1081
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 46 65
        19 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3301 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 18 65
        184 3 14 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3329 ordered_query1271
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 18 46 49
        184 3 12 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4373 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 18 49
        19 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4401 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2123_1304 :
    rowColumnCheck integerGrams directData pair2123 1304 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair1304
    1304 pair_query1304.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair1304
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair1304
      49 65 23 39 0
      0 0 0 0
      pair_query2123.permutations pair_query1304.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair1304
        2123 1304 171 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query1304
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 39 65
        187 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 23 65
        16 1 22 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0888 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 39 49
        16 1 18 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 23 49
        187 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4394 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2123_1348 :
    rowColumnCheck integerGrams directData pair2123 1348 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair1348
    1348 pair_query1348.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair1348
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair1348
      49 65 24 40 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2123.permutations pair_query1348.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair1348
        2123 1348 171 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query1348
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 40 65
        179 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 24 65
        24 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 40 49
        24 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 24 49
        179 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2123_1387 :
    rowColumnCheck integerGrams directData pair2123 1387 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair1387
    1387 pair_query1387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair1387
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair1387
      49 65 25 37 0
      0 0 0 0
      pair_query2123.permutations pair_query1387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair1387
        2123 1387 171 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query1387
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 37 65
        51 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 25 65
        152 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 37 49
        152 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 25 49
        51 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4392 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2123_1429 :
    rowColumnCheck integerGrams directData pair2123 1429 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair1429
    1429 pair_query1429.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair1429
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair1429
      49 65 26 38 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2123.permutations pair_query1429.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair1429
        2123 1429 171 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query1429
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 38 65
        59 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3309 ordered_query2611
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 26 65
        144 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 38 49
        144 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4381 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 38 26 49
        59 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4393 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2123_1660 :
    rowColumnCheck integerGrams directData pair2123 1660 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair1660
    1660 pair_query1660.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair1660
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair1660
      49 65 32 44 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2123.permutations pair_query1660.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair1660
        2123 1660 171 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query1660
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 44 65
        49 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 32 65
        154 3 14 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3327 ordered_query2209
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 32 44 49
        154 3 12 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4387 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 32 49
        49 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2123_2123 :
    rowColumnCheck integerGrams directData pair2123 2123 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair2123
    2123 pair_query2123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair2123
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair2123
      49 65 49 65 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2123.permutations pair_query2123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair2123
        2123 2123 171 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query2123
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 65 65
        0 0 49 65 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 49 65
        171 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 65 49
        171 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 49 49
        0 0 65 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4404 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2123_2204 :
    rowColumnCheck integerGrams directData pair2123 2204 = true := by
  apply row_decoded_column integerGrams directData pair2123 pair2204
    2204 pair_query2204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2123 pair2204
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2123 pair2204
      49 65 55 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2123.permutations pair_query2204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2123 pair2204
        2123 2204 171 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2123 pair_query2204
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 59 65
        170 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3338 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 55 65
        1 1 22 28 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 59 49
        1 1 38 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 55 49
        170 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4414 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2124_0177 :
    rowColumnCheck integerGrams directData pair2124 177 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair0177
    177 pair_query0177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair0177
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair0177
      49 66 2 46 0
      0 0 0 0
      pair_query2124.permutations pair_query0177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair0177
        2124 177 169 3 7 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query0177
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 46 66
        17 1 12 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 46 2 66
        184 3 14 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3329 ordered_query0200
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 2 46 49
        184 3 11 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4424 ordered_query3131
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 2 49
        17 1 39 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1562 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2124_1080 :
    rowColumnCheck integerGrams directData pair2124 1080 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair1080
    1080 pair_query1080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair1080
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair1080
      49 66 18 45 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2124.permutations pair_query1080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair1080
        2124 1080 169 3 7 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query1080
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 45 66
        19 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 18 66
        186 3 14 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query1272
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 18 45 49
        186 3 13 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4440 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 18 49
        19 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4467 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2124_1394 :
    rowColumnCheck integerGrams directData pair2124 1394 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair1394
    1394 pair_query1394.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair1394
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair1394
      49 66 25 44 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2124.permutations pair_query1394.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair1394
        2124 1394 169 3 7 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query1394
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 44 66
        51 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3308 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 44 25 66
        154 3 14 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3327 ordered_query1741
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 25 44 49
        154 3 13 17 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4447 ordered_query2997
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 25 49
        51 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4466 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2124_1584 :
    rowColumnCheck integerGrams directData pair2124 1584 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair1584
    1584 pair_query1584.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair1584
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair1584
      49 66 30 39 0
      0 0 0 0
      pair_query2124.permutations pair_query1584.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair1584
        2124 1584 169 3 7 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query1584
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 39 66
        185 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query2679
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 30 66
        16 1 22 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0889 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 39 49
        16 1 19 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0792 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 39 30 49
        185 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4461 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2124_1621 :
    rowColumnCheck integerGrams directData pair2124 1621 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair1621
    1621 pair_query1621.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair1621
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair1621
      49 66 31 40 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2124.permutations pair_query1621.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair1621
        2124 1621 169 3 7 3 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query1621
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 40 66
        177 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query2746
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 31 66
        24 2 22 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 40 49
        24 2 16 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4453 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 40 31 49
        177 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4462 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2124_1653 :
    rowColumnCheck integerGrams directData pair2124 1653 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair1653
    1653 pair_query1653.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair1653
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair1653
      49 66 32 37 0
      0 0 0 0
      pair_query2124.permutations pair_query1653.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair1653
        2124 1653 169 3 7 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query1653
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 37 66
        49 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 32 66
        152 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 37 49
        152 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4454 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 32 49
        49 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4459 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2124_1688 :
    rowColumnCheck integerGrams directData pair2124 1688 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair1688
    1688 pair_query1688.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair1688
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair1688
      49 66 33 38 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2124.permutations pair_query1688.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair1688
        2124 1688 169 3 7 4 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query1688
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 38 66
        57 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3316 ordered_query2612
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 33 66
        144 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3321 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 38 49
        144 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4455 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 38 33 49
        57 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4460 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2124_2124 :
    rowColumnCheck integerGrams directData pair2124 2124 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair2124
    2124 pair_query2124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair2124
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair2124
      49 66 49 66 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2124.permutations pair_query2124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair2124
        2124 2124 169 3 7 7 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query2124
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 66 66
        0 0 49 66 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 49 66
        169 3 14 14 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3349 ordered_query3349
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 49 66 49
        169 3 17 17 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4471 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 49 49
        0 0 66 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4471 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2124_2215 :
    rowColumnCheck integerGrams directData pair2124 2215 = true := by
  apply row_decoded_column integerGrams directData pair2124 pair2215
    2215 pair_query2215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2124 pair2215
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2124 pair2215
      49 66 56 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2124.permutations pair_query2215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2124 pair2215
        2124 2215 169 3 7 8 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2124 pair_query2215
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 59 66
        168 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3339 ordered_query4019
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 56 66
        1 1 22 29 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0909 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 59 49
        1 1 39 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 59 56 49
        168 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4481 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
  · exact scalar056_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
