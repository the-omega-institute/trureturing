/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/Columns05
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0508_2250 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/Columns05.coefficient_0508_2250
   digest: Exact coefficient_0508_2250 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_2250 :
    rowColumnCheck integerGrams directData pair0508 2250 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2250
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2250
      8 8 60 60 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2250
        508 2250 0 0 8 60 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 60 8
        212 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0596 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2257 :
    rowColumnCheck integerGrams directData pair0508 2257 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2257
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2257
      8 8 61 61 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2257
        508 2257 0 0 8 61 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 61 8
        80 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2263 :
    rowColumnCheck integerGrams directData pair0508 2263 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2263
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2263
      8 8 62 62 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2263
        508 2263 0 0 8 62 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 62 8
        16 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0598 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_2268 :
    rowColumnCheck integerGrams directData pair0508 2268 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2268
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2268
      8 8 63 63 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2268
        508 2268 0 0 8 63 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 63 8
        20 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2272 :
    rowColumnCheck integerGrams directData pair0508 2272 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2272
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2272
      8 8 64 64 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2272
        508 2272 0 0 8 64 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 64 8
        86 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0600 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2275 :
    rowColumnCheck integerGrams directData pair0508 2275 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2275
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2275
      8 8 65 65 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2275
        508 2275 0 0 8 65 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 65 8
        118 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0601 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2277 :
    rowColumnCheck integerGrams directData pair0508 2277 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2277
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2277
      8 8 66 66 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2277
        508 2277 0 0 8 66 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 66 8
        116 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0602 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0509_0001 :
    rowColumnCheck integerGrams directData pair0509 1 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0001
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0001
      8 9 0 1 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0509.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0001
        509 1 8 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 1 9
        68 1 10 1 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0076
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 0 9
        76 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0009
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 0 1 8
        76 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0603 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 1 0 8
        68 1 11 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0604 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0440 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0509_0134 :
    rowColumnCheck integerGrams directData pair0509 134 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0134
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0134
      8 9 2 3 0
      0 0 0 0
      pair_query0509.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0134
        509 134 8 1 2 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 3 9
        204 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0210
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 2 9
        196 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0143
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 2 3 8
        196 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0605 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 3 2 8
        204 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0606 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_0263 :
    rowColumnCheck integerGrams directData pair0509 263 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0263
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0263
      8 9 4 5 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0509.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0263
        509 263 8 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 5 9
        64 1 20 31 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0344
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0831 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 4 9
        72 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0277
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 4 5 8
        72 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0607 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 5 4 8
        64 1 21 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0608 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0870 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0509_0388 :
    rowColumnCheck integerGrams directData pair0509 388 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0388
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0388
      8 9 6 7 0
      0 0 0 0
      pair_query0509.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0388
        509 388 8 1 2 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 7 9
        200 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 6 9
        192 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0411
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 6 7 8
        192 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0609 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 6 8
        200 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0610 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_0509 :
    rowColumnCheck integerGrams directData pair0509 509 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0509
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0509
      8 9 8 9 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0509.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0509
        509 509 8 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 9 9
        0 0 8 9 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 8 9
        8 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0545
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 8 9 8
        8 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0611 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 8 8
        0 0 9 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0612 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0611 (by decide +kernel))
  · exact scalar057_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
